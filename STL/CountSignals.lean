module

public import STL.Countermodels
public import STL.CountTraces

/-!
# Separation on complete cumulative-count signals

The model class includes unbounded nonnegative time and does not bound the
number of events. Counts are natural-valued, monotone, and locally constant
immediately to the right. They vanish before time zero, and departures
never exceed arrivals.

Every valid finite timestamped queue embeds into this class with the same
cumulative counts, so the finite countermodels also separate on the whole class.
-/

@[expose] public section

namespace STL

open Common.Queue

noncomputable section

theorem no_STL_defines_maximumLatency_on_count_traces
    (convention : UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ExpressesOnCountTraces convention Δ φ := by
  rintro ⟨φ, hφ⟩
  apply no_STL_defines_maximumLatency convention Δ hΔ
  refine ⟨φ, ?_⟩
  intro w hw
  exact hφ (CountTrace.ofWord w hw)

theorem no_pointwise_transformation_defines_maximumLatency_on_count_traces
    (g : (ℝ × ℝ) → ℝ × ℝ) (convention : UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w : CountTrace,
      sat convention (fun t => g (w.signal t)) φ 0 ↔ w.maximumLatency Δ := by
  rintro ⟨φ, hφ⟩
  apply no_pointwise_transformation_defines_maximumLatency g convention Δ hΔ
  refine ⟨φ, ?_⟩
  intro w hw
  exact hφ (CountTrace.ofWord w hw)

end

end STL
