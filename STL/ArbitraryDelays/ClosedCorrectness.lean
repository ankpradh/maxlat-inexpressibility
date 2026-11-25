module

public import STL.ArbitraryDelays.ClosedFormula
public import STL.ArbitraryDelays.Soundness
public import STL.ArbitraryDelays.Completeness
public import STL.StrictWords

/-! Correctness of the arbitrary-delay encoding for the `closed` until
convention on all strict finite valid words. -/

@[expose] public section

namespace STL.ClosedDelayEncoding

noncomputable section

open Common.Queue ArbitraryDelayEncoding DelayCoding

theorem goodCode_latency_bound (C : Coding Pattern) (a : ℚ) (ha : 0 < (a : ℝ))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {w : Word} (hw : StrictValid w) {c : ℝ} (hc : 0 ≤ c)
    (h : sat .closed (signal w) (goodCode C a Δ) c) :
    count w .arrival c ≤ count w .departure (c + Δ) := by
  obtain ⟨T, hT⟩ := goodCode_implies_codeAt C a ha Δ hw.2 hc h
  exact hT.latency_bound hw.1 hΔ

theorem latencyFormula_sound (C : Coding Pattern) (a : ℚ) (ha : 0 < (a : ℝ))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) {w : Word} (hw : StrictValid w)
    (h : sat .closed (signal w) (latencyFormula C a Δ) 0) : MaximumLatency Δ w := by
  intro t ht
  have hglobal := (sat_always _ _ (by norm_num : (0 : ℝ) ≤ 0)).mp h t ht
  by_cases hb : count w .departure t < count w .arrival t
  · have hbusy : sat .closed (signal w) busy t := (sat_busy_word _ _).mpr hb
    have hcl := (sat_implication _ _ _ _).mp hglobal hbusy
    have hclose := (sat_rightClosure _ _ ht).mp hcl
    obtain ⟨εA, hεA, hA⟩ := (count_isClock w .arrival).2 t
    obtain ⟨εD, hεD, hD⟩ := (count_isClock w .departure).2 (t + Δ)
    obtain ⟨c, htc, hcε, hcode⟩ := hclose (min εA εD) (lt_min hεA hεD)
    have hbound : count w .arrival c ≤ count w .departure (c + Δ) := by
      rcases (UntilTranslation.sat_disjunction _ _ _ _ _).mp hcode with he | hg
      · exact emptyWithin_bound hw.2 (ht.trans htc) he
      · exact goodCode_latency_bound C a ha hΔ hw (ht.trans htc) hg
    have hcA : c < t + εA := by linarith [min_le_left εA εD]
    have hcD : c + Δ < (t + Δ) + εD := by linarith [min_le_right εA εD]
    rw [hA c htc hcA, hD (c + Δ) (by linarith) hcD] at hbound
    exact hbound
  · have hvalid := hw.2.2 t ht
    have he : count w .arrival t = count w .departure t := by omega
    rw [he]
    exact (count_isClock w .departure).1 (by linarith)

theorem latencyFormula_complete (C : Coding Pattern) (a : ℝ) (ha : 0 < a)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hstep : 2 * a ≤ Δ) {w : Word} (hw : StrictValid w)
    (hm : MaximumLatency Δ w) : sat .closed (signal w) (latencyFormula C a Δ) 0 := by
  apply (sat_always _ _ (by norm_num : (0 : ℝ) ≤ 0)).mpr
  intro t ht
  apply (sat_implication _ _ _ _).mpr
  intro hb
  apply (sat_rightClosure _ _ ht).mpr
  intro ε hε
  obtain ⟨c, htc, hcε, hcode⟩ := ArbitraryDelayEncoding.dense_good_codes C hΔ hw hm ht hb hε
  obtain ⟨T, hC⟩ := ArbitraryDelayEncoding.goodCode_implies_codeAt C Δ w (ht.trans htc) hcode
  refine ⟨c, htc, hcε, (UntilTranslation.sat_disjunction _ _ _ _ _).mpr ?_⟩
  by_cases hgap : 2 * a < T - c
  · exact Or.inr (codeAt_implies_goodCode C a ha Δ hC hgap)
  · left
    apply (sat_eventually _ _ _ _).mpr
    exact ⟨T, hC.first.start_nonneg.trans hC.first.start_lt.le, hC.first.start_lt.le,
      ⟨by linarith [hC.first.start_lt], by linarith⟩, hC.first.empty_at⟩

theorem latencyFormula_correct (C : Coding Pattern) (a : ℚ) (ha : 0 < (a : ℝ))
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hstep : 2 * (a : ℝ) ≤ Δ) (w : Word) (hw : StrictValid w) :
    sat .closed (signal w) (latencyFormula C a Δ) 0 ↔ MaximumLatency Δ w :=
  ⟨latencyFormula_sound C a ha hΔ hw, latencyFormula_complete C a ha hΔ hstep hw⟩

theorem zero_latency_iff (w : Word) (hw : StrictValid w) :
    sat .closed (signal w) (always empty) 0 ↔ MaximumLatency 0 w := by
  rw [sat_always _ _ (by norm_num : (0 : ℝ) ≤ 0)]
  constructor
  · intro h t ht
    have he := (sat_empty_word _ _).mp (h t ht)
    simpa only [add_zero, he] using (Nat.le_refl (count w .departure t))
  · intro h t ht
    have hb := h t ht
    rw [add_zero] at hb
    exact (sat_empty_word _ _).mpr (Nat.le_antisymm hb (hw.2.2 t ht))

end

end STL.ClosedDelayEncoding

namespace STL

noncomputable section

open DelayCoding

def closedLatencyFormula (Δ : ℝ) : Formula :=
  if h : 0 < Δ then
    let a : ℚ := Classical.choose (exists_rat_btwn (show (0 : ℝ) < Δ / 3 by linarith))
    ClosedDelayEncoding.latencyFormula wordCoding a Δ
  else ArbitraryDelayEncoding.always ArbitraryDelayEncoding.empty

theorem closedLatencyFormula_correct {Δ : ℝ} (hΔ : 0 ≤ Δ) (w : Word) (hw : StrictValid w) :
    sat .closed (signal w) (closedLatencyFormula Δ) 0 ↔ MaximumLatency Δ w := by
  by_cases hpos : 0 < Δ
  · let a : ℚ := Classical.choose (exists_rat_btwn (show (0 : ℝ) < Δ / 3 by linarith))
    have ha := Classical.choose_spec (exists_rat_btwn (show (0 : ℝ) < Δ / 3 by linarith))
    have ha0 : 0 < (a : ℝ) := ha.1
    have hasmall : (a : ℝ) < Δ / 3 := ha.2
    simp only [closedLatencyFormula, dite_eq_left hpos]
    exact ClosedDelayEncoding.latencyFormula_correct wordCoding a ha0 hΔ (by linarith) w hw
  · have hz : Δ = 0 := by linarith
    subst Δ
    simp only [closedLatencyFormula, lt_self_iff_false]
    exact ClosedDelayEncoding.zero_latency_iff w hw

theorem exists_STL_defines_maximumLatency_closed (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ∃ φ : Formula, ExpressesOnStrictWords .closed Δ φ :=
  ⟨closedLatencyFormula Δ, closedLatencyFormula_correct hΔ⟩

end

end STL
