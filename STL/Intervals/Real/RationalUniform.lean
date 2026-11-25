module

public import STL.Intervals.Real.Schedules
public import STL.Intervals.Rational.Observations
public import STL.Intervals.Rational.MetricLift

/-! The rational-endpoint proof uses one fixed number of events for every
choice of endpoint values. This uniformity makes arithmetic transfer possible. -/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

open STL.WordSchedules STL.RationalIntervals Temporal

namespace Expr

def rank : Expr α → ℕ
  | .atom _ | .top => 0
  | .neg φ => φ.rank
  | .and φ ψ => max φ.rank ψ.rank
  | .until _ φ ψ => max (ψ.rank + 1) (φ.rank + 2)

@[simp] theorem rank_toFormula (φ : Expr α) (θ : α → ℝ) :
    STL.TemporalEF.rank (φ.toFormula θ) = φ.rank := by
  induction φ <;> simp_all [toFormula, rank, STL.TemporalEF.rank]

end Expr

theorem Expr.uniform_rational_countermodels (φ : Expr α) :
    ∃ N : ℕ, ∀ θ : α → ℚ, (∀ i, 0 ≤ θ i) → ∀ Δ : ℝ, 0 < Δ →
      ∃ a d a' d' : Fin N → ℝ,
        CounterSchedules (φ.toFormula (fun i => (θ i : ℝ))) Δ a d a' d' := by
  let ps := φ.atoms
  obtain ⟨N, r, s, hrs, hsN, hcut, hpre, hpost⟩ :=
    STL.CountBlocks.indistinguishable_cuts φ.rank (arrivalColor ps)
  have hrN : r ≤ N := (hrs.trans hsN).le
  refine ⟨N, ?_⟩
  intro θ hθ Δ hΔ
  let F := φ.toFormula (fun i => (θ i : ℝ))
  have hF : UsesIntervals F := φ.rational θ hθ
  obtain ⟨qs, hqs, hsets⟩ := finite_delay_thresholds (STL.Formula.delays F) hF
  obtain ⟨T, hT, hsmall, hgrid⟩ := exists_small_grid qs hqs (show 0 < Δ / 64 by positivity)
  obtain ⟨C, hC, hend⟩ := exists_placement hT hΔ hsmall
  let K := queue T C N r r
  let L := queue T C N s r
  have hphase := phase_EF (arrivalColor ps) (departureColor ps N) φ.rank N r s r hpre hpost
  have D : MetricLift.Data T ps (STL.Formula.delays F)
      (phaseModel (arrivalColor ps) (departureColor ps N) N r r)
      (phaseModel (arrivalColor ps) (departureColor ps N) N s r) (signal K) (signal L) := by
    refine ⟨phaseModel_order _ _ _ _ _, phaseModel_order _ _ _ _ _, ?_, ?_⟩
    · intro n p q h
      exact phase_label_preserves_atoms hT C ps hrN hsN.le hrN hcut h n
    · exact MetricLift.grid_delay hT hgrid hsets
  have htimed := MetricLift.lift hT D hphase (fun _ : Unit => 0)
  have hg : TemporalEF.EF (STL.atoms F) (STL.Formula.delays F) (signal K) (signal L)
      (TemporalEF.rank F) TemporalEF.initial := by
    simp only [F, Expr.atoms_toFormula, Expr.rank_toFormula]
    convert htimed using 1
    ext i
    all_goals simp [TemporalEF.initial, MetricLift.timedPosition,
      OrderEF.Position.diagonal, timed, stamp]
  obtain ⟨a, d, hK⟩ := queue_schedules T C hrN hrN
  obtain ⟨a', d', hL⟩ := queue_schedules T C hsN.le hrN
  have hOK : OrderedSchedules a d := orderedSchedules_of_strictTimed (by rw [hK]; exact strictTimed_queue hT C N r r)
  have hOL : OrderedSchedules a' d' := orderedSchedules_of_strictTimed (by rw [hL]; exact strictTimed_queue hT C N s r)
  have hgood : MaximumLatency Δ (word a d) := by rw [hK]; exact maximumLatency_good hT C hC hrN
  have hbad : ¬ MaximumLatency Δ (word a' d') := by rw [hL]; exact not_maximumLatency_bad hT C hC hrs
  refine ⟨a, d, a', d', hOK, hOL, ?_, ?_, (hOK.latency_iff Δ).mp hgood,
    fun h => hbad ((hOL.latency_iff Δ).mpr h), ?_⟩
  · intro i
    constructor
    · apply (queue_bounded hT C N r r (a i, .arrival) _).trans hend
      rw [←hK]
      simp [word, events]
    · apply (queue_bounded hT C N r r (d i, .departure) _).trans hend
      rw [←hK]
      simp [word, events]
  · intro i
    constructor
    · apply (queue_bounded hT C N s r (a' i, .arrival) _).trans hend
      rw [←hL]
      simp [word, events]
    · apply (queue_bounded hT C N s r (d' i, .departure) _).trans hend
      rw [←hL]
      simp [word, events]
  · intro c
    rw [hK, hL]
    exact TemporalEF.preserves_at_zero c F hg

end

end STL.RealIntervals
