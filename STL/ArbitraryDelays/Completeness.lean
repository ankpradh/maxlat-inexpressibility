module

public import STL.ArbitraryDelays.Agreement
public import STL.ArbitraryDelays.QueueEnd

/-! Every strict valid word that satisfies maximum latency satisfies
`latencyFormula` under the `halfOpen` until convention. -/

@[expose] public section

namespace STL.ArbitraryDelayEncoding

noncomputable section

open Common.Queue DelayCoding WordCuts

theorem FirstEmpty.through {w : Word} {c T : ℝ} (h : FirstEmpty (signal w) c T) :
    FirstEmpty (signal (WordCuts.through w T)) c T := by
  refine ⟨h.start_nonneg, h.start_lt, ?_, ?_⟩
  · apply (sat_empty_word _ _).mpr
    rw [count_through, count_through, min_self]
    exact (sat_empty_word _ _).mp h.empty_at
  · intro v hcv hvT
    apply (sat_busy_word _ _).mpr
    rw [count_through, count_through, min_eq_left hvT.le]
    exact (sat_busy_word _ _).mp (h.busy_before v hcv hvT)

/-- In a strict valid word that satisfies maximum latency, every right
neighborhood of a time where `busy` holds contains a time where `goodCode`
holds. -/
theorem dense_good_codes (C : Coding Pattern) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {w : Word} (hw : StrictValid w) (hm : MaximumLatency Δ w)
    {t : ℝ} (ht : 0 ≤ t) (hb : sat .halfOpen (signal w) busy t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c, t ≤ c ∧ c < t + ε ∧ sat .halfOpen (signal w) (goodCode C Δ) c := by
  obtain ⟨T, hF⟩ := firstEmpty_exists hw.2 (eventuallyEmpty_of_maximumLatency hΔ hw.2 hm) ht hb
  let P : Pattern := (WordCuts.through w T, T)
  let u := min T (t + ε)
  have htu : t < u := lt_min hF.start_lt (by linarith)
  obtain ⟨x, hxl, hxu, hx⟩ := C.dense_fiber P (show T - u < T - t by linarith)
  let c := T - x
  have htc : t ≤ c := by dsimp [c]; linarith
  have hcu : c < u := by dsimp [c]; linarith
  have hcT : c < T := hcu.trans_le (min_le_left _ _)
  have hcε : c < t + ε := hcu.trans_le (min_le_right _ _)
  have hdecode : C.decode (T - c) = P := by
    have htime : T - c = x := by dsimp [c]; ring
    rw [htime]
    exact hx
  have hT0 : 0 ≤ T := ht.trans hF.start_lt.le
  have hFc := hF.at_later htc hcT
  have hPvalid : StrictValid P.1 := through_strictValid hw hT0
  have hPmax : MaximumLatency Δ P.1 :=
    through_maximumLatency hΔ hT0 hm ((sat_empty_word _ _).mp hF.empty_at)
  have hPend : ∀ q ∈ P.1, q.1 ≤ P.2 := by
    intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  have hPfirst : FirstEmpty (signal P.1) c P.2 := hFc.through
  have htag : T - c ∈ tagSet C Δ := by
    simp only [tagSet, Set.mem_ofPred_eq, hdecode]
    have htime : P.2 - (T - c) = c := by dsimp [P]; ring
    rw [htime]
    exact ⟨hPvalid, hPmax, hPend, hPfirst⟩
  have hcode : CodeAt C Δ w c T := by
    refine ⟨hFc, htag, ?_, ?_⟩
    · intro v hcv hvT _ e
      rw [hdecode]
      have htime : v + (P.2 - T) = v := by dsimp [P]; ring
      rw [htime]
      simp only [P, count_through, min_eq_left hvT.le]
    · intro e
      rw [hdecode]
      simp only [P, count_through, min_self]
  exact ⟨c, htc, hcε, codeAt_implies_goodCode C Δ w hcode⟩

theorem latencyFormula_complete (C : Coding Pattern) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {w : Word} (hw : StrictValid w) (hm : MaximumLatency Δ w) :
    sat .halfOpen (signal w) (latencyFormula C Δ) 0 := by
  apply (sat_always _ _ (by norm_num : (0 : ℝ) ≤ 0)).mpr
  intro t ht
  apply (sat_implication _ _ _ _).mpr
  intro hb
  apply (sat_rightClosure _ _ ht).mpr
  intro ε hε
  exact dense_good_codes C hΔ hw hm ht hb hε

end

end STL.ArbitraryDelayEncoding
