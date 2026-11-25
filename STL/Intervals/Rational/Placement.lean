module

public import STL.Intervals.Rational.QueueProperties

/-! Put the four cells near Δ, 3Δ/2, 7Δ/4, 9Δ/4. Their phase bands
are disjoint, but the latency inequalities have a wide positive margin. -/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

def cellAt (T x : ℝ) : ℕ := ⌈x / T⌉₊

theorem cellAt_bounds {T x : ℝ} (hT : 0 < T) (hx : 0 ≤ x) :
    x ≤ (cellAt T x : ℝ) * T ∧ ((cellAt T x : ℝ) + 1) * T < x + 2 * T := by
  have hlo := Nat.le_ceil (x / T)
  have hhi := Nat.ceil_lt_add_one (div_nonneg hx hT.le)
  change x / T ≤ (cellAt T x : ℝ) at hlo
  change (cellAt T x : ℝ) < x / T + 1 at hhi
  have hl := (div_le_iff₀ hT).mp hlo
  have hh := (mul_lt_mul_iff_left₀ hT).mpr hhi
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hT), one_mul] at hh
  constructor <;> linarith

theorem exists_placement {T Δ : ℝ} (hT : 0 < T) (hΔ : 0 < Δ) (hsmall : T < Δ / 64) :
    ∃ C : Cells, LatencyCells T Δ C ∧ ((C.d₂ : ℝ) + 1) * T < 3 * Δ := by
  let a₁ := cellAt T Δ
  let a₂ := cellAt T (3 * Δ / 2)
  let d₁ := cellAt T (7 * Δ / 4)
  let d₂ := cellAt T (9 * Δ / 4)
  have h1 := cellAt_bounds hT hΔ.le
  have h2 := cellAt_bounds hT (show 0 ≤ 3 * Δ / 2 by positivity)
  have h3 := cellAt_bounds hT (show 0 ≤ 7 * Δ / 4 by positivity)
  have h4 := cellAt_bounds hT (show 0 ≤ 9 * Δ / 4 by positivity)
  have ha : a₁ < a₂ := by
    have hlt : (a₁ : ℝ) * T < (a₂ : ℝ) * T := by dsimp [a₁, a₂]; linarith
    exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hlt
  have had : a₂ < d₁ := by
    have hlt : (a₂ : ℝ) * T < (d₁ : ℝ) * T := by dsimp [a₂, d₁]; linarith
    exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hlt
  have hd : d₁ < d₂ := by
    have hlt : (d₁ : ℝ) * T < (d₂ : ℝ) * T := by dsimp [d₁, d₂]; linarith
    exact_mod_cast (mul_lt_mul_iff_left₀ hT).mp hlt
  refine ⟨⟨a₁, a₂, d₁, d₂, ha, had, hd⟩, ?_, ?_⟩
  · change ((d₁ : ℝ) + 1) * T ≤ (a₁ : ℝ) * T + Δ ∧
      ((d₂ : ℝ) + 1) * T ≤ (a₂ : ℝ) * T + Δ ∧ ((a₁ : ℝ) + 1) * T + Δ < (d₂ : ℝ) * T
    dsimp [a₁, a₂, d₁, d₂]
    constructor
    · linarith
    · constructor <;> linarith
  · change ((d₂ : ℝ) + 1) * T < 3 * Δ
    dsimp [d₂]
    linarith

theorem queue_bounded {T : ℝ} (hT : 0 < T) (C : Cells) (N k d : ℕ) :
    ∀ q ∈ queue T C N k d, q.1 < ((C.d₂ : ℝ) + 1) * T := by
  intro q hq
  simp only [queue, List.mem_append] at hq
  rcases hq with (hq | hq) | (hq | hq)
  all_goals obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  · have := (stamp_bounds hT C.a₁ (eventPhase 1 k i)).2
    have := cell_end_le hT (C.ha.trans (C.had.trans C.hd))
    linarith
  · have := (stamp_bounds hT C.a₂ (eventPhase 2 (N - k) i)).2
    have := cell_end_le hT (C.had.trans C.hd)
    linarith
  · have := (stamp_bounds hT C.d₁ (eventPhase 3 d i)).2
    have := cell_end_le hT C.hd
    linarith
  · exact (stamp_bounds hT C.d₂ _).2

end

end STL.RationalIntervals
