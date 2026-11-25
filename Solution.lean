module

public import Main

/-!
# Proofs of the main results

Each statement of `Challenge` is proved by the corresponding theorem of the
formalization, whose definitions are the ones `Challenge` restates.
-/

@[expose] public section

set_option autoImplicit false

namespace MaxLatInexpressibility

open Temporal Temporal.TPTLQueues

/-- No continuous-time TPTL formula defines maximum latency, stated with
cumulative counts as `a(t) ≤ d(t + δ)`, on valid queue traces. -/
theorem tptl_not_expresses_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ :=
  Temporal.TPTLQueues.not_defines_cumulative_maxLatency_of_pos hδ

/-- The same separation under non-strict until. -/
theorem tptl_nonStrict_not_expresses_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ :=
  Temporal.TPTLQueues.not_defines_cumulative_maxLatency_nonStrict_of_pos hδ

/-- The TPTL separation with maximum latency stated per packet. -/
theorem tptl_not_expresses_perPacket_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔ Q.MaxLatency δ :=
  Temporal.TPTLQueues.not_defines_validQueues_of_pos hδ

theorem tptl_nonStrict_not_expresses_perPacket_maxLatency {Clock : Type*}
    [DecidableEq Clock] {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ :=
  Temporal.TPTLQueues.not_defines_validQueues_nonStrict_of_pos hδ

/-- The separation persists when the propositions of the formula are
themselves defined by TPTL formulas over arrivals and departures. -/
theorem tptl_not_expresses_maxLatency_under_tptl_definitions
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.Holds (TPTL.definedSignal θ Q.signal) φ ↔ Q.MaxLatency δ :=
  Temporal.TPTLQueues.not_defines_under_tptl_encoding_of_pos θ hδ

theorem tptl_nonStrict_not_expresses_maxLatency_under_tptl_definitions
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.NonStrictHolds (TPTL.nonStrictDefinedSignal θ Q.signal) φ ↔
        Q.MaxLatency δ :=
  Temporal.TPTLQueues.not_defines_under_nonStrict_tptl_encoding_of_pos θ hδ

/-- The separation persists when the propositions of the formula are
themselves defined by TPTL formulas over arrivals and departures, and the
trace is presented by any timed state sequence with that signal. -/
theorem tptl_not_expresses_maxLatency_under_interval_encoding
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    (E : Queue → TimedStateSequence AP)
    (hE : ∀ Q, (E Q).signal = TPTL.definedSignal θ Q.signal)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      (E Q).Holds φ ↔ Q.MaxLatency δ :=
  Temporal.TPTLQueues.not_defines_under_interval_encoding_of_pos θ E hE hδ

theorem tptl_nonStrict_not_expresses_maxLatency_under_interval_encoding
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    (E : Queue → TimedStateSequence AP)
    (hE : ∀ Q, (E Q).signal = TPTL.nonStrictDefinedSignal θ Q.signal)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      (E Q).NonStrictHolds φ ↔ Q.MaxLatency δ :=
  Temporal.TPTLQueues.not_defines_under_interval_encoding_nonStrict_of_pos θ E hE hδ

/-- No continuous-time MTL formula with rational interval endpoints defines
maximum latency on valid queue traces. -/
theorem mtl_not_expresses_maxLatency {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : Queue, MTL.Holds Q.signal φ ↔ Q.MaxLatency δ :=
  Temporal.MTL.not_defines_maximumLatency_of_pos hδ

theorem mtl_nonStrict_not_expresses_maxLatency {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : Queue, MTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ :=
  Temporal.MTL.not_defines_maximumLatency_nonStrict_of_pos hδ

/-- No Boolean STL formula over the cumulative arrival and departure counts
defines maximum latency, under any of the three until conventions. -/
theorem stl_not_expresses_maxLatency
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, STL.ExpressesOnCountTraces convention Δ φ :=
  STL.no_STL_defines_maximumLatency_on_count_traces convention Δ hΔ

/-- The STL separation after any fixed pointwise transformation of the
count signal. -/
theorem stl_not_expresses_maxLatency_after_pointwise_transformation
    (g : (ℝ × ℝ) → ℝ × ℝ) (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w : STL.CountTrace,
      STL.sat convention (fun t => g (w.signal t)) φ 0 ↔ w.maximumLatency Δ :=
  STL.no_pointwise_transformation_defines_maximumLatency_on_count_traces g convention Δ hΔ

/-- The STL separation on finite valid event lists in which every arrival
eventually departs. -/
theorem stl_not_expresses_maxLatency_on_finite_words
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w : STL.Word, STL.Valid w → STL.EveryArrivalDeparts w →
      (STL.sat convention (STL.signal w) φ 0 ↔ STL.MaximumLatency Δ w) :=
  STL.no_STL_defines_maximumLatency_even_when_every_arrival_departs convention Δ hΔ

/-- Real interval constraints do not define maximum latency on finite valid
words with strictly increasing timestamps. -/
theorem stl_intervals_not_expresses_maxLatency_on_strict_words
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, STL.RealIntervals.UsesIntervals φ ∧
      STL.ExpressesOnStrictWords convention Δ φ :=
  STL.RealIntervals.not_defines_maximumLatency_of_pos convention hΔ

/-- The interval separation persists when all events occur before `3 * Δ`
and every arrival eventually departs. -/
theorem stl_intervals_not_expresses_maxLatency_on_bounded_strict_words
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, STL.RealIntervals.UsesIntervals φ ∧
      ∀ w : STL.Word, STL.StrictValid w → STL.EveryArrivalDeparts w →
        (∀ e ∈ w, e.1 < 3 * Δ) →
        (STL.sat convention (STL.signal w) φ 0 ↔ STL.MaximumLatency Δ w) :=
  STL.RealIntervals.not_defines_maximumLatency_on_fixed_window_of_pos convention hΔ

open LHA.Core LHA.General Common.Labels

/-- No linear hybrid automaton with finitely many locations and variables
and countably many edges accepts exactly the maximum-latency words among
finite timed words in which all arrivals precede all departures. -/
theorem lha_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A δ :=
  LHA.General.unrestrictedFiniteLHA_not_expresses_maxLat A δ hδ

/-- The LHA separation for any fixed initial valuation. -/
theorem lha_not_expresses_maxLatency_from_initial_valuation {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [DecidableEq Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (v0 : LHValuation Var)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ (∀ n (arr dep : Fin n → ℝ),
      LHA.Words.StrictSchedule arr → LHA.Words.StrictSchedule dep →
      (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) → (∀ i j, arr i < dep j) →
      (CLAcceptsFrom A v0 (absoluteQueueWord arr dep) ↔
        Common.Queue.MaxLat (LHA.Words.scheduleTrace arr dep) δ)) :=
  LHA.General.arbitraryInitialLHA_not_expresses_maxLat A v0 δ hδ

attribute [local instance] LHA.General.instFintypeQueueLabel in
/-- The LHA separation for the integer-coefficient Cassez–Larsen syntax. -/
theorem cassezLarsen_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Fintype EdgeId]
    (A : CLAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toReal δ :=
  LHA.General.cassezLarsen_not_expresses_maxLat A δ hδ

/-- The separation for stopwatch automata, and hence for timed automata. -/
theorem stopwatch_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : StopwatchTau Loc Var QueueLabel EdgeId) (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toLHA δ :=
  LHA.General.stopwatchTau_not_expresses_maxLat A δ hδ

end MaxLatInexpressibility
