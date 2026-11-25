# Correspondence with the paper

This file is a guide to the Lean formalization of the paper's proofs. It explains how the results for TPTL, MTL, STL, LHA, TA, and SWA are organized and identifies the source files and declarations corresponding to each definition, lemma, and theorem listed below.

Results appear in the order of the corresponding paper sections, with their LaTeX labels in parentheses. When a paper lemma uses a general mathematical result proved separately from its application to queue traces or automata, both Lean declarations are included.

## TPTL and MTL

We use an Ehrenfeucht–Fraïssé (EF) game to show that no TPTL formula expresses maximum latency. In this game, Spoiler selects times in either of two traces, and Duplicator responds in the other trace. A winning strategy for Duplicator over sufficiently many rounds ensures that a given formula has the same truth value on both traces. For each proposed defining formula, the proof constructs two periodic queue traces with such a strategy, although only one satisfies maximum latency.

The remaining results establish equivalence of interval and signal representations, justify proposition substitution, and transfer the separation to MTL through a satisfaction-preserving translation.

All declaration names in this section omit the common namespace prefix `Temporal`.

| Paper result | Lean source | Declarations |
| --- | --- | --- |
| Preservation for continuous TPTL (`lem:tptl-ef-preservation`) | [FullEF.lean](TPTL/FullEF.lean) | `TPTLFullEF.preserves`, `TPTLFullEF.preserves_holds` |
| Finite game types (`lem:finite-order-game-types`) | [OrderEF.lean](TPTL/OrderEF.lean) | `OrderEF.signature_eq_ef`, `OrderEF.finite_signature_pigeonhole`, `OrderEF.EF.sum` |
| Validity of the periodic queues (`lem:tptl-periodic-validity`) | [ValidQueues.lean](TPTL/ValidQueues.lean) | `TPTLQueues.periodic_causal`, `TPTLQueues.periodic_distinct`, `TPTLQueues.periodic_locallyFinite`, `TPTLQueues.periodicQueue` |
| Indistinguishable periodic traces (`lem:tptl-periodic-ef-pair`) | [PhaseEF.lean](TPTL/PhaseEF.lean), [TimedLift.lean](TPTL/TimedLift.lean), [PositiveLatency.lean](TPTL/PositiveLatency.lean) | `TPTLPhaseEF.exists_unequal_phase_ef`, `TPTLTimedLift.phaseEF_to_timedEF`, `TPTLQueues.periodic_indistinguishable_le` |
| Continuous-time TPTL separation (`thm:maxlat-tptl-ef-separation`) | [PositiveLatency.lean](TPTL/PositiveLatency.lean) | `TPTLQueues.validQueue_countermodels_of_pos`, `TPTLQueues.not_defines_validQueues_of_pos` |
| Non-strict continuous until (`cor:maxlat-tptl-nonstrict-separation`) | [NonStrict.lean](TPTL/NonStrict.lean), [PositiveLatency.lean](TPTL/PositiveLatency.lean) | `TPTL.sat_nonStrictToStrict`, `TPTLQueues.not_defines_validQueues_nonStrict_of_pos` |
| Equivalence of interval and signal representations (`lem:tptl-interval-signal-equivalence`) | [IntervalSemantics.lean](TPTL/IntervalSemantics.lean), [SignalRepresentation.lean](TPTL/SignalRepresentation.lean) | `TimedStateSequence.sat_iff_signal`, `TimedStateSequence.nonStrictSat_iff_signal`, `finitelyVariable_iff_has_presentation` |
| Substitution of propositions (`lem:tptl-defined-proposition-substitution`) | [DefinitionalEncoding.lean](TPTL/DefinitionalEncoding.lean) | `TPTL.sat_expandDefinitions`, `TPTL.holds_expandDefinitions` |
| Separation under TPTL definitions (`cor:tptl-defined-encoding-separation`) | [IntervalSeparation.lean](TPTL/IntervalSeparation.lean) | `TPTLQueues.not_defines_under_interval_encoding_of_pos`, `TPTLQueues.not_defines_under_interval_encoding_nonStrict_of_pos` |
| MTL separation (`cor:maxlat-mtl-separation`) | [MTL.lean](TPTL/MTL.lean) | `MTL.translate_correct`, `MTL.translate_nonStrict_correct`, `MTL.not_defines_maximumLatency_of_pos`, `MTL.not_defines_maximumLatency_nonStrict_of_pos` |

In the TPTL construction, we list arrival and departure times by their indices, but in the paper, we also use cumulative counts. The equivalence between these two forms is proved by `TPTLQueues.Queue.maxLatency_iff_counts` in [QueueCounts.lean](TPTL/QueueCounts.lean), which also contains `TPTLQueues.not_defines_cumulative_maxLatency_of_pos` and `TPTLQueues.not_defines_cumulative_maxLatency_nonStrict_of_pos` for the count formulation under strict and non-strict until, respectively.

For the game construction, we describe time by a period number and a position within that period. The ordered sets in [DenseBlock.lean](TPTL/DenseBlock.lean) and [Periods.lean](TPTL/Periods.lean) are related to the nonnegative real timeline by order isomorphisms, so these coordinates include every time at which a formula can be evaluated. Extending the phase strategy to the complete periodic traces also requires preservation of clock comparisons. The common-denominator construction and the corresponding comparison results are proved in [RationalGrid.lean](TPTL/RationalGrid.lean).

## STL

For STL, we choose two distinct departure counts that no atomic predicate of the formula can distinguish when paired with a common arrival count. The resulting finite queue traces have cumulative-count signals that differ only at those selected values. Induction on formulas proves agreement on every subformula at every time, although only one trace satisfies maximum latency.

The declarations belong to the namespace `STL`, except for the shared lemma `Common.FiniteColouring.homogeneous_pair`, whose full name is given.

| Paper argument or result | Lean source | Declarations |
| --- | --- | --- |
| One pair of counts agreeing on every atom | [FiniteColouring.lean](Common/FiniteColouring.lean), [Continuous.lean](STL/Continuous.lean) | `Common.FiniteColouring.homogeneous_pair`, `separating_counts` |
| Preservation of satisfaction from agreement on atoms | [Continuous.lean](STL/Continuous.lean) | `sat_congr` |
| STL separation (`thm:maxlat-stl-separation`) | [Countermodels.lean](STL/Countermodels.lean), [CountSignals.lean](STL/CountSignals.lean) | `countermodels`, `no_STL_defines_maximumLatency_even_when_every_arrival_departs`, `no_STL_defines_maximumLatency_on_count_traces` |
| Separation after a fixed pointwise transformation | [Continuous.lean](STL/Continuous.lean), [CountSignals.lean](STL/CountSignals.lean) | `sat_composePredicates`, `no_pointwise_transformation_defines_maximumLatency_on_count_traces` |

The count-signal calculations are first proved for latency bound one in [UnitCountermodels.lean](STL/UnitCountermodels.lean). [Countermodels.lean](STL/Countermodels.lean) then rescales the construction to every positive real bound and represents each trace as a finite list of timestamped events. These results hold for strict until and for non-strict until whose left operand is required on $[t,u)$, including the convention that also requires the left operand at the witness time $u$.

### Results on strict finite words

We also consider valid finite words whose timestamps are strictly increasing. When the delay set of every until is a finite Boolean combination of comparisons with nonnegative real thresholds, maximum latency remains inexpressible on these words. When the delay set may be any set of reals, a formula defining maximum latency exists for every until convention with non-computable functions.

The declaration names in this subsection omit the common namespace prefix `STL`, except for the shared lemma `Common.LinearArithmetic.forall_rat_implies_forall_real`, whose full name is given.

| Argument or result | Lean source | Declarations |
| --- | --- | --- |
| Strict finite words and expressibility | [Words.lean](STL/Words.lean) | `StrictTimed`, `StrictValid`, `ExpressesOnStrictWords` |
| Standard real intervals and their separation | [Syntax.lean](STL/Intervals/Syntax.lean), [Separation.lean](STL/Intervals/Separation.lean) | `Interval`, `Formula.untilInterval`, `StandardIntervals.UsesIntervals`, `StandardIntervals.not_defines_maximumLatency_of_pos` |
| Separation with rational thresholds | [Separation.lean](STL/Intervals/Rational/Separation.lean) | `RationalIntervals.countermodels`, `RationalIntervals.not_defines_maximumLatency_of_pos` |
| Transfer from rational to real thresholds | [Transfer.lean](Common/LinearArithmetic/Transfer.lean), [Separation.lean](STL/Intervals/Real/Separation.lean) | `Common.LinearArithmetic.forall_rat_implies_forall_real`, `RealIntervals.Expr.real_countermodels` |
| Separation with real thresholds | [Separation.lean](STL/Intervals/Real/Separation.lean) | `RealIntervals.not_defines_maximumLatency_of_pos`, `RealIntervals.not_defines_maximumLatency_on_fixed_window_of_pos` |
| Definability with arbitrary delay sets | [Definability.lean](STL/ArbitraryDelays/Definability.lean) | `latencyFormulaFor_correct`, `exists_STL_defines_maximumLatency_all_conventions` |

Every single interval with nonnegative endpoints is a finite Boolean combination of thresholds, so the separation for `RealIntervals.UsesIntervals` implies the one for `StandardIntervals.UsesIntervals`.

## LHA, TA, and SWA

The LHA proof uses parameterized finite timed words in which all arrivals precede all departures. A word satisfies the latency bound when its arrival and departure parameter vectors are equal, and violates the bound when the vectors differ. Consequently, an automaton expressing maximum latency must have disjoint sets of boundary configurations of accepting runs for distinct parameters. 

Affine representations of runs and a finite partition by signs allows for a dimension bound on each part. Together with the Baire category theorem, this bound yields a contradiction when there are more timing parameters than real coordinates in a boundary configuration.

We first prove the separation for invariant-free LHA. A language-preserving elimination of location invariants and scaling of observed time helps extend the result to the general LHA model and every positive latency bound. Subsequently, Timed and stopwatch automata inherit the separation being subclasses of LHA.

The following tables omit the common namespace prefix `LHA`.

| Paper result | Lean source | Declarations |
| --- | --- | --- |
| Linear hybrid automaton (`def:lha-model`) | [LinearHybridAutomata.lean](LHA/Core/LinearHybridAutomata.lean), [SegmentEncoding.lean](LHA/General/SegmentEncoding.lean), [CLRuns.lean](LHA/General/CLRuns.lean) | `Core.LinearHybridAutomaton`, `General.CLObservedRuns` |
| Latency of the parameterized words (`lem:lha-parameterized-latency`) | [PairedAntichain.lean](LHA/Core/PairedAntichain.lean), [StrictFoolingRelation.lean](LHA/Core/StrictFoolingRelation.lean), [ScheduleTrace.lean](LHA/Words/ScheduleTrace.lean) | `Core.crossing_rejects_both_crossed_suffixes`, `Words.scheduleTrace_maxLat_iff` |
| Separation of boundary configurations (`lem:lha-boundary-separation`) | [StrictFoolingRelation.lean](LHA/Core/StrictFoolingRelation.lean), [LHAMaxLatencyRecognizer.lean](LHA/Core/LHAMaxLatencyRecognizer.lean) | `Core.usefulConfigurations_nonempty`, `Core.usefulConfigurations_pairwise_disjoint` |
| Affine representation of accepting runs (`lem:lha-affine-run-representation`) | [AffineLHAEncoding.lean](LHA/Core/AffineLHAEncoding.lean), [ActualRunExtraction.lean](LHA/Core/ActualRunExtraction.lean) | `Core.affineRunValid_to_observedRuns`, `Core.lhaRuns_to_affineRunValid`, `Core.pairedRunValid_of_observedRuns` |
| Finite partition by signs (`lem:lha-sign-partition`) | [AffineFormulaCells.lean](LHA/Core/AffineFormulaCells.lean) | `Core.signCellDomain_open`, `Core.signCell_valid` |
| Dimension bound from boundary equality (`lem:lha-affine-dimension-bound`) | [CountableCellObstruction.lean](LHA/Core/CountableCellObstruction.lean) | `Core.constraintCell_ker_le`, `Core.constraintCell_input_rank_le_config_rank`, `Core.constraintCell_input_rank_le` |
| Maximum-latency separation for invariant-free LHA (`lem:swa-lha-preliminary-bound`) | [CountableCellObstruction.lean](LHA/Core/CountableCellObstruction.lean), [AffineFormulaCells.lean](LHA/Core/AffineFormulaCells.lean), [LHASeparation.lean](LHA/Core/LHASeparation.lean) | `Core.no_countable_constraintCell_cover`, `Core.no_countable_finiteAffineRunRelation`, `Core.invariantFreeLHA_not_defines_pairedMaxLat` |
| Elimination of location invariants (`lem:lha-invariant-elimination`) | [FullRunEquivalence.lean](LHA/General/FullRunEquivalence.lean) | `General.normalization_full_language_equivalence` |
| Scaling observed time (`lem:lha-time-scaling`) | [TimeScaling.lean](LHA/General/TimeScaling.lean), [LHATimeScaling.lean](LHA/Core/LHATimeScaling.lean) | `General.CLAcceptsObserved_scale_iff`, `Core.maxLat_divide_iff`, `Core.invariantFreeLHA_not_defines_fixedMaxLat` |
| LHA separation (`thm:maxlat-strict-swa-lha-separation`) | [Separation.lean](LHA/General/Separation.lean) | `General.unrestrictedFiniteLHA_not_expresses_maxLat` |

The files in `LHA/General/` prove invariant elimination using Boolean invariant formulas, guards for open segments, subdivision of continuous transitions, and simulation of runs. The language-equivalence theorem allows consecutive continuous transitions or consecutive discrete transitions in both the original and the constructed automaton, as explained by the run semantics in the paper. In [InitialValuation.lean](LHA/General/InitialValuation.lean), `General.shifted_language_equivalence` proves that the substitution $\nu=z+v_0$ preserves the observed language for any fixed initial valuation.

| Consequence | Lean source | Declaration |
| --- | --- | --- |
| Cassez–Larsen LHA | [Separation.lean](LHA/General/Separation.lean) | `General.cassezLarsen_not_expresses_maxLat` |
| Timed automata | [TimedWordDomains.lean](LHA/Core/TimedWordDomains.lean) | `Core.timedAutomaton_not_defines_weakMaxLat` |
| Standard stopwatch automata | [TimedWordDomains.lean](LHA/Core/TimedWordDomains.lean) | `Core.standardSWA_not_defines_weakMaxLat` |
| Cassez–Larsen stopwatch automata | [TimedWordDomains.lean](LHA/Core/TimedWordDomains.lean) | `Core.cassezLarsenSWA_not_defines_weakMaxLat` |
| The paper's $\mathrm{SWA}_\tau$ subclass | [Stopwatch.lean](LHA/General/Stopwatch.lean) | `General.stopwatchTau_not_expresses_maxLat` |
| Arbitrary fixed initial valuations | [InitialValuation.lean](LHA/General/InitialValuation.lean) | `General.arbitraryInitialLHA_not_expresses_maxLat` |

In `General.StopwatchTau`, variables have derivatives zero or one and may be reset to fixed nonnegative constants. Guards and invariants are Boolean linear formulas, and runs may contain silent transitions and unobservable delays. Because the counterexample timed words already have strictly increasing timestamps, the timed-word domain results also establish separation on valid finite traces that allow simultaneous events.
