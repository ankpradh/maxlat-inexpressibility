module

public import STL.ArbitraryDelays.Formula
public import STL.WordCuts

/-! Empty endpoints and truncation of finite valid queue words. -/

@[expose] public section

namespace STL.ArbitraryDelayEncoding

noncomputable section

open Common.Queue WordCuts

def horizon : Word → ℝ
  | [] => 0
  | q :: w => max q.1 (horizon w)

theorem horizon_nonneg (w : Word) : 0 ≤ horizon w := by
  induction w with
  | nil => rfl
  | cons q w ih => exact ih.trans (le_max_right _ _)

theorem time_le_horizon {w : Word} {q : ℝ × Event} (hq : q ∈ w) : q.1 ≤ horizon w := by
  induction w with
  | nil => simp at hq
  | cons q' w ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_max_left _ _
      · exact (ih hq).trans (le_max_right _ _)

theorem count_saturated {w : Word} {H t : ℝ}
    (hH : ∀ q ∈ w, q.1 ≤ H) (ht : H ≤ t) (e : Event) : count w e t = count w e H := by
  unfold count
  congr 1
  apply List.filter_congr
  intro q hq
  simp [(hH q hq).trans ht, hH q hq]

theorem eventuallyEmpty_of_maximumLatency {w : Word} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hw : Valid w) (hm : MaximumLatency Δ w) : EventuallyEmpty w := by
  let H := horizon w
  have hH : 0 ≤ H := horizon_nonneg w
  have ht : ∀ q ∈ w, q.1 ≤ H := fun _ hq => time_le_horizon hq
  have hb := hm H hH
  rw [count_saturated ht (show H ≤ H + Δ by linarith) .departure] at hb
  have he : count w .arrival H = count w .departure H :=
    Nat.le_antisymm hb (hw.2 H hH)
  refine ⟨H, hH, ?_⟩
  intro t hHt
  rw [count_saturated ht hHt .arrival, count_saturated ht hHt .departure]
  exact he

theorem through_strictValid {w : Word} {T : ℝ} (hw : StrictValid w) (hT : 0 ≤ T) :
    StrictValid (through w T) := by
  have hs : StrictTimed (through w T) := by
    refine ⟨?_, hw.1.2.filter _⟩
    intro q hq
    exact hw.1.1 q (List.mem_filter.mp hq).1
  refine ⟨hs, ⟨⟨hs.1, hs.2.imp fun h => h.le⟩, ?_⟩⟩
  intro t ht
  rw [count_through, count_through]
  exact hw.2.2 (min t T) (le_min ht hT)

theorem through_maximumLatency {w : Word} {T Δ : ℝ} (hΔ : 0 ≤ Δ) (_hT : 0 ≤ T)
    (hm : MaximumLatency Δ w) (he : count w .arrival T = count w .departure T) :
    MaximumLatency Δ (through w T) := by
  intro t ht
  rw [count_through, count_through]
  by_cases htT : t ≤ T
  · rw [min_eq_left htT]
    by_cases huT : t + Δ ≤ T
    · rw [min_eq_left huT]
      exact hm t ht
    · rw [min_eq_right (le_of_not_ge huT), ← he]
      exact (count_isClock w .arrival).1 htT
  · have hTt : T ≤ t := (lt_of_not_ge htT).le
    have hTu : T ≤ t + Δ := by linarith
    rw [min_eq_right hTt, min_eq_right hTu, he]

theorem firstEmpty_of_future {w : Word} (hw : Valid w) {t : ℝ}
    (ht : 0 ≤ t) (hb : sat .halfOpen (signal w) busy t)
    (he : ∃ u, t ≤ u ∧ sat .halfOpen (signal w) empty u) :
    ∃ T, FirstEmpty (signal w) t T := by
  classical
  let S : Set ℝ := {u | t ≤ u ∧ sat .halfOpen (signal w) empty u}
  have hSne : S.Nonempty := he
  have hSbdd : BddBelow S := ⟨t, fun _ hu => hu.1⟩
  let T := sInf S
  have htT : t ≤ T := le_csInf hSne (fun _ hu => hu.1)
  have hT0 : 0 ≤ T := ht.trans htT
  have hTempty : sat .halfOpen (signal w) empty T := by
    obtain ⟨εA, hεA, hA⟩ := (count_isClock w .arrival).2 T
    obtain ⟨εD, hεD, hD⟩ := (count_isClock w .departure).2 T
    let ε := min εA εD
    have hε : 0 < ε := lt_min hεA hεD
    have hex : ∃ u ∈ S, u < T + ε := by
      by_contra hn
      push Not at hn
      have : T + ε ≤ T := le_csInf hSne hn
      linarith
    obtain ⟨u, huS, huε⟩ := hex
    have hTu : T ≤ u := csInf_le hSbdd huS
    have huA : u < T + εA := by linarith [min_le_left εA εD]
    have huD : u < T + εD := by linarith [min_le_right εA εD]
    have heq := (sat_empty_word w u).mp huS.2
    rw [hA u hTu huA, hD u hTu huD] at heq
    exact (sat_empty_word _ _).mpr heq
  have htT' : t < T := by
    rcases htT.eq_or_lt with h | h
    · exact False.elim (busy_not_empty _ _ hb (h.symm ▸ hTempty))
    · exact h
  refine ⟨T, ht, htT', hTempty, ?_⟩
  intro v htv hvT
  apply (sat_busy_word _ _).mpr
  have hvalid := hw.2 v (ht.trans htv)
  by_contra hnb
  have hve : count w .arrival v = count w .departure v := by omega
  have hvS : v ∈ S := ⟨htv, (sat_empty_word _ _).mpr hve⟩
  exact not_le_of_gt hvT (csInf_le hSbdd hvS)

theorem firstEmpty_exists {w : Word} (hw : Valid w) (he : EventuallyEmpty w)
    {t : ℝ} (ht : 0 ≤ t) (hb : sat .halfOpen (signal w) busy t) :
    ∃ T, FirstEmpty (signal w) t T := by
  obtain ⟨H, _, htail⟩ := he
  apply firstEmpty_of_future hw ht hb
  exact ⟨max t H, le_max_left _ _, (sat_empty_word _ _).mpr (htail _ (le_max_right _ _))⟩

end

end STL.ArbitraryDelayEncoding
