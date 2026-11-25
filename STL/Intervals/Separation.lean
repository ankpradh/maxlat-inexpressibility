module

public import STL.Intervals.Syntax
public import STL.Intervals.Real.Separation

/-!
# Separation for standard real-interval STL

Formulas whose delay sets are single intervals are a special case of the
separation for finite Boolean combinations of real thresholds. Both theorems
concern valid finite words with strictly increasing timestamps.
-/

@[expose] public section

namespace STL.StandardIntervals

/-- Standard real intervals do not define maximum latency on strict words. -/
theorem not_defines_maximumLatency_of_pos (c : UntilConvention)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ φ : Formula, UsesIntervals φ ∧ ExpressesOnStrictWords c Δ φ := by
  rintro ⟨φ, hI, hφ⟩
  exact RealIntervals.not_defines_maximumLatency_of_pos c hΔ
    ⟨φ, hI.to_realIntervals, hφ⟩

/-- The interval separation holds with every event before `3 * Δ`
and every arrival eventually departing. -/
theorem not_defines_maximumLatency_on_fixed_window_of_pos (c : UntilConvention)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ φ : Formula, UsesIntervals φ ∧
      ∀ w : Word, StrictValid w → EveryArrivalDeparts w →
        (∀ e ∈ w, e.1 < 3 * Δ) →
        (sat c (signal w) φ 0 ↔ MaximumLatency Δ w) := by
  rintro ⟨φ, hI, hφ⟩
  exact RealIntervals.not_defines_maximumLatency_on_fixed_window_of_pos c hΔ
    ⟨φ, hI.to_realIntervals, hφ⟩

end STL.StandardIntervals
