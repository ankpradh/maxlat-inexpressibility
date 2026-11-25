module

public import STL.Intervals.Rational.Observations
public import STL.Intervals.Rational.Placement
public import STL.Intervals.Rational.MetricLift

/-!
# Rational-interval separation on strict finite words

Unbounded temporal operators and arbitrary predicates of the current counts
are permitted. Both counterexamples finish before `3 * Δ`, and the same pair
preserves truth under each until convention.
-/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

open Temporal
open STL.TemporalEF (delays rank)

theorem countermodels (φ : Formula) (hφ : UsesIntervals φ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ K L : Word, StrictValid K ∧ StrictValid L ∧
      EveryArrivalDeparts K ∧ EveryArrivalDeparts L ∧
      (∀ e ∈ K, e.1 < 3 * Δ) ∧ (∀ e ∈ L, e.1 < 3 * Δ) ∧
      MaximumLatency Δ K ∧ ¬ MaximumLatency Δ L ∧
      ∀ c : UntilConvention, (sat c (signal K) φ 0 ↔ sat c (signal L) φ 0) := by
  obtain ⟨qs, hqs, hsets⟩ := finite_delay_thresholds (delays φ) hφ
  obtain ⟨T, hT, hsmall, hgrid⟩ := exists_small_grid qs hqs (show 0 < Δ / 64 by positivity)
  obtain ⟨C, hC, hend⟩ := exists_placement hT hΔ hsmall
  let ps := atoms φ
  obtain ⟨N, r, s, hrs, hsN, hcut, hpre, hpost⟩ :=
    STL.CountBlocks.indistinguishable_cuts (rank φ) (arrivalColor ps)
  have hrN : r ≤ N := (hrs.trans hsN).le
  let K := queue T C N r r
  let L := queue T C N s r
  have hphase := phase_EF (arrivalColor ps) (departureColor ps N) (rank φ)
    N r s r hpre hpost
  have D : MetricLift.Data T ps (delays φ)
      (phaseModel (arrivalColor ps) (departureColor ps N) N r r)
      (phaseModel (arrivalColor ps) (departureColor ps N) N s r) (signal K) (signal L) := by
    refine ⟨phaseModel_order _ _ _ _ _, phaseModel_order _ _ _ _ _, ?_, ?_⟩
    · intro n p q h
      exact phase_label_preserves_atoms hT C ps hrN hsN.le hrN hcut h n
    · exact MetricLift.grid_delay hT hgrid hsets
  have htimed := MetricLift.lift hT D hphase (fun _ : Unit => 0)
  have heq : TemporalEF.EF ps (delays φ) (signal K) (signal L) (rank φ)
      TemporalEF.initial := by
    convert htimed using 1
    ext i
    all_goals
      simp [TemporalEF.initial, MetricLift.timedPosition,
        Temporal.OrderEF.Position.diagonal, timed, stamp]
  refine ⟨K, L, strictValid_queue hT C hrN hrN, strictValid_queue hT C hsN.le hrN,
    all_depart hT C hrN hrN, all_depart hT C hsN.le hrN, ?_, ?_,
    maximumLatency_good hT C hC hrN, not_maximumLatency_bad hT C hC hrs, ?_⟩
  · intro e he
    exact (queue_bounded hT C N r r e he).trans hend
  · intro e he
    exact (queue_bounded hT C N s r e he).trans hend
  · intro c
    exact TemporalEF.preserves_at_zero c φ heq

theorem not_defines_maximumLatency_of_pos (c : UntilConvention)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ φ : Formula, UsesIntervals φ ∧ ExpressesOnStrictWords c Δ φ := by
  rintro ⟨φ, hI, hφ⟩
  obtain ⟨K, L, hK, hL, _, _, _, _, hg, hb, heq⟩ := countermodels φ hI hΔ
  exact hb ((hφ L hL).mp ((heq c).mp ((hφ K hK).mpr hg)))

/-- The separating words finish before `3 * Δ`, and every arrival departs. -/
theorem not_defines_maximumLatency_on_fixed_window_of_pos (c : UntilConvention)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ φ : Formula, UsesIntervals φ ∧
      ∀ w : Word, StrictValid w → EveryArrivalDeparts w →
        (∀ e ∈ w, e.1 < 3 * Δ) →
        (sat c (signal w) φ 0 ↔ MaximumLatency Δ w) := by
  rintro ⟨φ, hI, hφ⟩
  obtain ⟨K, L, hK, hL, hdK, hdL, htK, htL, hg, hb, heq⟩ := countermodels φ hI hΔ
  exact hb ((hφ L hL hdL htL).mp ((heq c).mp ((hφ K hK hdK htK).mpr hg)))

end

end STL.RationalIntervals
