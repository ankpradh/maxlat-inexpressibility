module

public import STL.Intervals.Rational.Bursts

/-!
# Validity and latency of the rational-interval countermodels

Four separated bursts give strict timestamps. Their arrival and departure
counts establish queue validity, eventual departure of every arrival, and
the latency distinction obtained by changing the arrival cut.
-/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

theorem strictTimed_append {w w' : Word} (h : StrictTimed w) (h' : StrictTimed w')
    (hc : ∀ a ∈ w, ∀ b ∈ w', a.1 < b.1) : StrictTimed (w ++ w') := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.1 a ha
    · exact h'.1 a ha
  · exact List.pairwise_append.mpr ⟨h.2, h'.2, hc⟩

theorem bursts_separated {T : ℝ} (hT : 0 < T) {n n' : ℕ} (hn : n < n')
    (j j' : Fin 5) (m m' : ℕ) (e e' : Common.Queue.Event) :
    ∀ a ∈ burst T n j m e, ∀ b ∈ burst T n' j' m' e', a.1 < b.1 := by
  intro a ha b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨i', rfl⟩ := List.mem_ofFn.mp hb
  exact stamp_lt_of_cell_lt hT hn _ _

theorem strictTimed_queue {T : ℝ} (hT : 0 < T) (C : Cells) (N k d : ℕ) :
    StrictTimed (queue T C N k d) := by
  apply strictTimed_append
  · exact strictTimed_append (burst_strictTimed hT _ _ _ _) (burst_strictTimed hT _ _ _ _)
      (bursts_separated hT C.ha _ _ _ _ _ _)
  · exact strictTimed_append (burst_strictTimed hT _ _ _ _) (burst_strictTimed hT _ _ _ _)
      (bursts_separated hT C.hd _ _ _ _ _ _)
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha | ha <;>
      rcases List.mem_append.mp hb with hb | hb
    · exact bursts_separated hT (C.ha.trans C.had) _ _ _ _ _ _ a ha b hb
    · exact bursts_separated hT (C.ha.trans (C.had.trans C.hd)) _ _ _ _ _ _ a ha b hb
    · exact bursts_separated hT C.had _ _ _ _ _ _ a ha b hb
    · exact bursts_separated hT (C.had.trans C.hd) _ _ _ _ _ _ a ha b hb

theorem cell_end_le {T : ℝ} (hT : 0 < T) {n m : ℕ} (hnm : n < m) :
    ((n : ℝ) + 1) * T ≤ (m : ℝ) * T := by
  have hc : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
  exact mul_le_mul_of_nonneg_right hc hT.le

theorem arrivals_le_total (T : ℝ) (C : Cells) {N k : ℕ} (hk : k ≤ N)
    (d : ℕ) (t : ℝ) : count (queue T C N k d) .arrival t ≤ N := by
  rw [count_queue_arrival]
  have := count_burst_le T C.a₁ 1 k .arrival t
  have := count_burst_le T C.a₂ 2 (N - k) .arrival t
  omega

theorem departures_le_total (T : ℝ) (C : Cells) {N d : ℕ} (hd : d ≤ N)
    (k : ℕ) (t : ℝ) : count (queue T C N k d) .departure t ≤ N := by
  rw [count_queue_departure]
  have := count_burst_le T C.d₁ 3 d .departure t
  have := count_burst_le T C.d₂ 4 (N - d) .departure t
  omega

theorem arrivals_all {T : ℝ} (hT : 0 < T) (C : Cells) {N k : ℕ} (hk : k ≤ N)
    (d : ℕ) {t : ℝ} (ht : ((C.a₂ : ℝ) + 1) * T ≤ t) :
    count (queue T C N k d) .arrival t = N := by
  have h1 : ((C.a₁ : ℝ) + 1) * T ≤ t := by
    have := cell_end_le hT C.ha
    linarith
  rw [count_queue_arrival, count_burst_after hT _ _ _ _ h1,
    count_burst_after hT _ _ _ _ ht, Nat.add_sub_of_le hk]

theorem departures_all {T : ℝ} (hT : 0 < T) (C : Cells) {N d : ℕ} (hd : d ≤ N)
    (k : ℕ) {t : ℝ} (ht : ((C.d₂ : ℝ) + 1) * T ≤ t) :
    count (queue T C N k d) .departure t = N := by
  have h1 : ((C.d₁ : ℝ) + 1) * T ≤ t := by
    have := cell_end_le hT C.hd
    linarith
  rw [count_queue_departure, count_burst_after hT _ _ _ _ h1,
    count_burst_after hT _ _ _ _ ht, Nat.add_sub_of_le hd]

theorem departures_zero {T : ℝ} (hT : 0 < T) (C : Cells) (N k d : ℕ)
    {t : ℝ} (ht : t < (C.d₁ : ℝ) * T) : count (queue T C N k d) .departure t = 0 := by
  have h2 : t < (C.d₂ : ℝ) * T := by
    have := cell_end_le hT C.hd
    linarith
  rw [count_queue_departure, count_burst_before hT _ _ _ _ ht,
    count_burst_before hT _ _ _ _ h2]

theorem strictValid_queue {T : ℝ} (hT : 0 < T) (C : Cells) {N k d : ℕ}
    (hk : k ≤ N) (hd : d ≤ N) : StrictValid (queue T C N k d) := by
  have hs := strictTimed_queue hT C N k d
  refine ⟨hs, ⟨⟨hs.1, hs.2.imp fun h => h.le⟩, ?_⟩⟩
  intro t ht
  by_cases h : t < (C.d₁ : ℝ) * T
  · rw [departures_zero hT C N k d h]
    exact Nat.zero_le _
  · rw [arrivals_all hT C hk d ((cell_end_le hT C.had).trans (le_of_not_gt h))]
    exact departures_le_total T C hd k t

def LatencyCells (T Δ : ℝ) (C : Cells) : Prop :=
  ((C.d₁ : ℝ) + 1) * T ≤ (C.a₁ : ℝ) * T + Δ ∧
  ((C.d₂ : ℝ) + 1) * T ≤ (C.a₂ : ℝ) * T + Δ ∧
  ((C.a₁ : ℝ) + 1) * T + Δ < (C.d₂ : ℝ) * T

theorem maximumLatency_good {T Δ : ℝ} (hT : 0 < T) (C : Cells)
    (hc : LatencyCells T Δ C) {N r : ℕ} (hr : r ≤ N) :
    MaximumLatency Δ (queue T C N r r) := by
  intro t ht
  by_cases h1 : t < (C.a₁ : ℝ) * T
  · have h2 : t < (C.a₂ : ℝ) * T := by
      have := cell_end_le hT C.ha
      linarith
    rw [count_queue_arrival, count_burst_before hT _ _ _ _ h1,
      count_burst_before hT _ _ _ _ h2]
    exact Nat.zero_le _
  by_cases h2 : t < (C.a₂ : ℝ) * T
  · have hD1 : ((C.d₁ : ℝ) + 1) * T ≤ t + Δ := by linarith [hc.1]
    rw [count_queue_arrival, count_burst_before hT _ _ _ _ h2,
      count_queue_departure, count_burst_after hT _ _ _ _ hD1]
    have := count_burst_le T C.a₁ 1 r .arrival t
    omega
  · rw [departures_all hT C hr r (by linarith [hc.2.1])]
    exact arrivals_le_total T C hr r t

theorem not_maximumLatency_bad {T Δ : ℝ} (hT : 0 < T) (C : Cells)
    (hc : LatencyCells T Δ C) {N r s : ℕ} (hrs : r < s) :
    ¬ MaximumLatency Δ (queue T C N s r) := by
  intro h
  let t : ℝ := ((C.a₁ : ℝ) + 1) * T
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hb := h t ht
  rw [count_queue_arrival, count_burst_after hT C.a₁ 1 s .arrival (le_refl t),
    count_queue_departure, count_burst_before hT C.d₂ 4 (N - r) .departure hc.2.2] at hb
  have := count_burst_le T C.d₁ 3 r .departure (t + Δ)
  omega

theorem all_depart {T : ℝ} (hT : 0 < T) (C : Cells) {N k d : ℕ}
    (hk : k ≤ N) (hd : d ≤ N) : EveryArrivalDeparts (queue T C N k d) := by
  apply everyArrivalDeparts_of_eventuallyEmpty
  refine ⟨((C.d₂ : ℝ) + 1) * T, by positivity, ?_⟩
  intro t ht
  have ha : ((C.a₂ : ℝ) + 1) * T ≤ t := by
    have := cell_end_le hT (C.had.trans C.hd)
    linarith
  rw [arrivals_all hT C hk d ha, departures_all hT C hd k ht]

end

end STL.RationalIntervals
