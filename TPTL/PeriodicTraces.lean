module

public import TPTL.PeriodLabels

/-! # Periodic signals over all nonnegative real times -/

@[expose] public section

namespace Temporal.TwoBlockTime

open Temporal
noncomputable section
namespace Point

def label (p : Point a d) : Set Phase.QueueAtom := Phase.label p.phase

theorem before_iff (p q : Point a d) :
    before p q ↔ p.period < q.period ∨
      (p.period = q.period ∧ Phase.before p.phase q.phase) := by
  unfold before normalized
  constructor
  · intro h
    by_cases hpq : p.period = q.period
    · right
      refine ⟨hpq, ?_⟩
      dsimp [Phase.before]
      rw [hpq] at h
      linarith
    · left
      rcases lt_or_gt_of_ne hpq with hpq | hqp
      · exact hpq
      · have hcast : (q.period : ℝ) + 1 ≤ p.period := by exact_mod_cast hqp
        have hp0 := Phase.coord_nonneg p.phase
        have hq1 := Phase.coord_lt_one q.phase
        exfalso
        nlinarith
  · rintro (hpq | ⟨heq, hpq⟩)
    · have hcast : (p.period : ℝ) + 1 ≤ q.period := by exact_mod_cast hpq
      have hp1 := Phase.coord_lt_one p.phase
      have hq0 := Phase.coord_nonneg q.phase
      nlinarith
    · rw [heq]
      dsimp [Phase.before] at hpq
      linarith

theorem before_irrefl (p : Point a d) : ¬ before p p := lt_irrefl _

theorem before_trans {p q u : Point a d} :
    before p q → before q u → before p u := lt_trans

def trace (T : ℝ) (hT : 0 < T) (a d : ℕ) : Trace Phase.QueueAtom :=
  fun t => label ((equivTime T hT : Point a d ≃ Time).symm t)

@[simp] theorem trace_at_point {T : ℝ} (hT : 0 < T) (p : Point a d) :
    trace T hT a d (equivTime T hT p) = label p := by
  simp [trace]

theorem before_symm_iff {T : ℝ} (hT : 0 < T) (p : Point a d) (u : Time) :
    before p ((equivTime T hT : Point a d ≃ Time).symm u) ↔
      equivTime T hT p < u := by
  rw [before_iff_equivTime_lt hT]
  simp

theorem symm_before_iff {T : ℝ} (hT : 0 < T) (u : Time) (p : Point a d) :
    before ((equivTime T hT : Point a d ≃ Time).symm u) p ↔
      u < equivTime T hT p := by
  rw [before_iff_equivTime_lt hT]
  simp

theorem elapsed_points {T : ℝ} (hT : 0 < T) (p u : Point a d) :
    Time.elapsed (equivTime T hT p) (equivTime T hT u) =
      stamp T u - stamp T p := rfl


end Point
end
end Temporal.TwoBlockTime
