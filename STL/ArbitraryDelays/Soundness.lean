module

public import STL.ArbitraryDelays.Agreement

/-! Every strict valid word that satisfies `latencyFormula` under the
`halfOpen` until convention satisfies maximum latency. -/

@[expose] public section

namespace STL.ArbitraryDelayEncoding

noncomputable section

open Common.Queue DelayCoding WordCuts

theorem CodeAt.latency_bound {C : Coding Pattern} {Δ : ℝ} {w : Word} {c T : ℝ}
    (h : CodeAt C Δ w c T) (hw : StrictTimed w) (hΔ : 0 ≤ Δ) :
    count w .arrival c ≤ count w .departure (c + Δ) := by
  let P := C.decode (T - c)
  have htag := h.tag
  change StrictValid P.1 ∧ MaximumLatency Δ P.1 ∧
    (∀ q ∈ P.1, q.1 ≤ P.2) ∧ FirstEmpty (signal P.1) (P.2 - (T - c)) P.2 at htag
  obtain ⟨hP, hmax, hend, hF⟩ := htag
  let aligned := shift P.1 (T - P.2)
  have hsorted : aligned.Pairwise (fun q q' => q.1 < q'.1) :=
    shift_pairwise hP.1.2 _
  have hp : ∀ u, c ≤ u → u ≤ T → ∀ e,
      count w e u % 2 = count aligned e u % 2 := by
    intro u hcu huT e
    rw [show count aligned e u = count P.1 e (u - (T - P.2)) from count_shift _ _ _ _]
    have htime : u - (T - P.2) = u + (P.2 - T) := by ring
    rw [htime]
    exact h.parities u hcu huT e
  have he : count w .arrival T = count w .departure T :=
    (sat_empty_word _ _).mp h.first.empty_at
  have he' : count aligned .arrival T = count aligned .departure T := by
    have htime : T - (T - P.2) = P.2 := by ring
    simp only [aligned, count_shift, htime]
    exact (sat_empty_word _ _).mp hF.empty_at
  have hend' : ∀ q ∈ aligned, q.1 ≤ T := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hh := hend p hp
    dsimp
    linarith
  have hbound : count aligned .arrival c ≤ count aligned .departure (c + Δ) := by
    have hb := hmax (P.2 - (T - c)) hF.start_nonneg
    have htime₁ : c - (T - P.2) = P.2 - (T - c) := by ring
    have htime₂ : c + Δ - (T - P.2) = P.2 - (T - c) + Δ := by ring
    simpa only [aligned, count_shift, htime₁, htime₂] using hb
  exact latency_bound_of_parity_match hw.2 hsorted h.first.start_nonneg h.first.start_lt.le
    hΔ hp he he' hend' hbound

theorem goodCode_latency_bound (C : Coding Pattern) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {w : Word} (hw : StrictTimed w) {c : ℝ} (hc : 0 ≤ c)
    (h : sat .halfOpen (signal w) (goodCode C Δ) c) :
    count w .arrival c ≤ count w .departure (c + Δ) := by
  obtain ⟨T, hT⟩ := goodCode_implies_codeAt C Δ w hc h
  exact hT.latency_bound hw hΔ

/-- This direction needs strict timestamps, because it recovers the future
events of the word from its arrival and departure parities. -/
theorem latencyFormula_sound (C : Coding Pattern) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {w : Word} (hw : StrictValid w)
    (h : sat .halfOpen (signal w) (latencyFormula C Δ) 0) : MaximumLatency Δ w := by
  intro t ht
  have hglobal := (sat_always (signal w) (implication busy (rightClosure (goodCode C Δ)))
    (by norm_num : (0 : ℝ) ≤ 0)).mp h t ht
  by_cases hb : count w .departure t < count w .arrival t
  · have hbusy := (sat_busy_word _ _).mpr hb
    have hcl := (sat_implication _ _ _ _).mp hglobal hbusy
    have hclose := (sat_rightClosure _ _ ht).mp hcl
    obtain ⟨εA, hεA, hA⟩ := (count_isClock w .arrival).2 t
    obtain ⟨εD, hεD, hD⟩ := (count_isClock w .departure).2 (t + Δ)
    obtain ⟨c, htc, hcε, hcode⟩ := hclose (min εA εD) (lt_min hεA hεD)
    have hbound := goodCode_latency_bound C hΔ hw.1 (ht.trans htc) hcode
    have hcA : c < t + εA := by linarith [min_le_left εA εD]
    have hcD : c + Δ < (t + Δ) + εD := by linarith [min_le_right εA εD]
    rw [hA c htc hcA, hD (c + Δ) (by linarith) hcD] at hbound
    exact hbound
  · have hvalid := hw.2.2 t ht
    have he : count w .arrival t = count w .departure t := by omega
    rw [he]
    exact (count_isClock w .departure).1 (by linarith)

end

end STL.ArbitraryDelayEncoding
