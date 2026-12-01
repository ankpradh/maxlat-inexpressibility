module

public import TPTL.QueueCounts
public import TPTL.MTL
public import STL.CountSignals
public import STL.Intervals.Separation
public import STL.Intervals.Rational.Separation
public import STL.ArbitraryDelays.Definability
public import LHA.General.FullRunEquivalence
public import LHA.General.TimeScaling
public import LHA.General.InitialValuation
public import LHA.General.Stopwatch
public import LHA.Core.TimedWordDomains

/-!
Maximum-latency inexpressibility in continuous-time TPTL and STL,
and in linear hybrid automata with their timed and stopwatch subclasses.
-/

@[expose] public section

#print axioms Temporal.TPTLFullEF.preserves_holds
#print axioms Temporal.finitelyVariable_iff_has_presentation
#print axioms Temporal.TPTLQueues.not_defines_validQueues_of_pos
#print axioms Temporal.TPTLQueues.not_defines_validQueues_nonStrict_of_pos
#print axioms Temporal.TPTLQueues.Queue.maxLatency_iff_counts
#print axioms Temporal.TPTLQueues.not_defines_cumulative_maxLatency_of_pos
#print axioms Temporal.TPTLQueues.not_defines_cumulative_maxLatency_nonStrict_of_pos
#print axioms Temporal.TPTLQueues.not_defines_under_interval_encoding_of_pos
#print axioms Temporal.TPTLQueues.not_defines_under_interval_encoding_nonStrict_of_pos
#print axioms Temporal.MTL.not_defines_maximumLatency_of_pos
#print axioms Temporal.MTL.not_defines_maximumLatency_nonStrict_of_pos

#print axioms STL.sat_congr
#print axioms STL.countermodels
#print axioms STL.no_STL_defines_maximumLatency_even_when_every_arrival_departs
#print axioms STL.no_STL_defines_maximumLatency_on_count_traces
#print axioms STL.no_pointwise_transformation_defines_maximumLatency_on_count_traces

#print axioms Common.LinearArithmetic.forall_rat_implies_forall_real
#print axioms STL.RationalIntervals.not_defines_maximumLatency_of_pos
#print axioms STL.RealIntervals.countermodels
#print axioms STL.RealIntervals.not_defines_maximumLatency_of_pos
#print axioms STL.RealIntervals.not_defines_maximumLatency_on_fixed_window_of_pos
#print axioms STL.StandardIntervals.not_defines_maximumLatency_of_pos
#print axioms STL.StandardIntervals.not_defines_maximumLatency_on_fixed_window_of_pos
#print axioms STL.latencyFormulaFor_correct
#print axioms STL.exists_STL_defines_maximumLatency_all_conventions

#print axioms LHA.General.normalization_language_equivalence
#print axioms LHA.General.unrestrictedFiniteLHA_not_expresses_maxLat
#print axioms LHA.General.cassezLarsen_not_expresses_maxLat
#print axioms LHA.General.normalization_full_language_equivalence
#print axioms LHA.General.CLAcceptsObserved_scale_iff
#print axioms LHA.General.arbitraryInitialLHA_not_expresses_maxLat
#print axioms LHA.General.stopwatchTau_not_expresses_maxLat
#print axioms LHA.Core.timedAutomaton_not_defines_weakMaxLat
#print axioms LHA.Core.standardSWA_not_defines_weakMaxLat
#print axioms LHA.Core.cassezLarsenSWA_not_defines_weakMaxLat
