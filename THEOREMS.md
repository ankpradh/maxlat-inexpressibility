# Correspondence with the paper

This file is a guide to the Lean formalization of the paper's proofs. It explains how the results for TPTL, MTL, STL, LHA, TA, and SWA are organized and identifies the source files and declarations corresponding to each definition, lemma, and theorem listed below.

Results appear in the order of the corresponding paper sections, with their LaTeX labels in parentheses. When a paper lemma uses a general mathematical result proved separately from its application to queue traces or automata, both Lean declarations are included.

## TPTL and MTL

We use an Ehrenfeucht–Fraïssé (EF) game to show that no TPTL formula expresses maximum latency. In this game, Spoiler selects times in either of two traces, and Duplicator responds in the other trace. A winning strategy for Duplicator over sufficiently many rounds ensures that a given formula has the same truth value on both traces. For each proposed defining formula, the proof constructs two periodic queue traces with such a strategy, although only one satisfies maximum latency.

All declaration names in this section omit the common namespace prefix `Temporal`.

| Paper result | Lean source | Declarations |
| --- | --- | --- |
| Count and timestamp equivalence (`lem:maxlat-count-timestamps`) | [QueueCounts.lean](TPTL/QueueCounts.lean) | `TPTLQueues.Queue.maxLatency_iff_counts` |
| Preservation for continuous TPTL (`lem:tptl-ef-preservation`) | [FullEF.lean](TPTL/FullEF.lean) | `TPTLFullEF.preserves`, `TPTLFullEF.preserves_holds` |
| Finite signatures (`lem:finite-order-game-types`) | [OrderEF.lean](TPTL/OrderEF.lean) | `OrderEF.signature_eq_ef`, `OrderEF.finite_signature_pigeonhole`, `OrderEF.EF.sum` |
| Phase strategies (`lem:tptl-phase-strategy`) | [TimedLift.lean](TPTL/TimedLift.lean) | `TPTLTimedLift.phaseEF_to_timedEF` |
| Validity of the periodic queues (`lem:tptl-periodic-validity`) | [ValidQueues.lean](TPTL/ValidQueues.lean) | `TPTLQueues.periodic_causal`, `TPTLQueues.periodic_distinct`, `TPTLQueues.periodic_locallyFinite`, `TPTLQueues.periodicQueue` |
| Indistinguishable periodic traces (`lem:tptl-periodic-ef-pair`) | [PhaseEF.lean](TPTL/PhaseEF.lean), [PositiveLatency.lean](TPTL/PositiveLatency.lean) | `TPTLPhaseEF.exists_unequal_phase_ef`, `TPTLQueues.periodic_indistinguishable_le` |
| Continuous-time TPTL separation (`thm:maxlat-tptl-ef-separation`) | [PositiveLatency.lean](TPTL/PositiveLatency.lean), [QueueCounts.lean](TPTL/QueueCounts.lean) | `TPTLQueues.validQueue_countermodels_of_pos`, `TPTLQueues.not_defines_cumulative_maxLatency_of_pos` |
| Non-strict continuous until (`cor:maxlat-tptl-nonstrict-separation`) | [NonStrict.lean](TPTL/NonStrict.lean), [QueueCounts.lean](TPTL/QueueCounts.lean) | `TPTL.sat_nonStrictToStrict`, `TPTLQueues.not_defines_cumulative_maxLatency_nonStrict_of_pos` |
| MTL separation (`cor:maxlat-mtl-separation`) | [MTL.lean](TPTL/MTL.lean) | `MTL.translate_correct`, `MTL.translate_nonStrict_correct`, `MTL.not_defines_maximumLatency_of_pos`, `MTL.not_defines_maximumLatency_nonStrict_of_pos` |

In the TPTL construction, we list arrival and departure times by their indices, and the paper states maximum latency with cumulative counts. `TPTLQueues.Queue.maxLatency_iff_counts` relates the two forms, so the per-packet results `TPTLQueues.not_defines_validQueues_of_pos` and `TPTLQueues.not_defines_validQueues_nonStrict_of_pos` in [PositiveLatency.lean](TPTL/PositiveLatency.lean) give the count formulation.

Beyond the paper, the formalization proves that the separation persists when the propositions are themselves defined by TPTL formulas over arrivals and departures, and when the trace is presented by any timed state sequence with that signal. These results are `TimedStateSequence.sat_iff_signal` and `finitelyVariable_iff_has_presentation` in [IntervalSemantics.lean](TPTL/IntervalSemantics.lean) and [SignalRepresentation.lean](TPTL/SignalRepresentation.lean), `TPTL.holds_expandDefinitions` in [DefinitionalEncoding.lean](TPTL/DefinitionalEncoding.lean), and `TPTLQueues.not_defines_under_interval_encoding_of_pos` in [IntervalSeparation.lean](TPTL/IntervalSeparation.lean).

For the game construction, we describe time by a period number and a position within that period. The ordered sets in [DenseBlock.lean](TPTL/DenseBlock.lean) and [Periods.lean](TPTL/Periods.lean) are related to the nonnegative real timeline by order isomorphisms, so these coordinates include every time at which a formula can be evaluated. Extending the phase strategy to the complete periodic traces also requires preservation of clock comparisons. The common-denominator construction and the corresponding comparison results are proved in [RationalGrid.lean](TPTL/RationalGrid.lean).

## STL

For STL, we compare two finite queue words made of four bursts of closely spaced events, two of arrivals followed by two of departures. Both words have $N$ arrivals and split the departures as $(r, N-r)$. They split the arrivals as $(r, N-r)$ and $(s, N-s)$ with $r<s$, and only the first word satisfies maximum latency. The events of a burst are evenly spaced, so changing the split moves the count increments inside both arrival bursts as well as the count between them.

`CountBlocks.indistinguishable_cuts` chooses $r$ and $s$ by pigeonhole, so that the two counts satisfy the same atomic predicates of the formula and both pairs of arrival blocks have the same EF types up to the quantifier rank of the formula. `RationalIntervals.phase_EF` combines the games on the blocks into a game on the whole word, and `RationalIntervals.MetricLift.lift` extends it to the timed game. Matched times carry the same block label, so the atoms of the formula agree on them. They also lie in the same cell of a grid of rational step `T` that divides every threshold. Whether a delay is below, equal to, or above a threshold $kT$ depends on the difference of the two cell indices and on the order of the two positions within their cells. The game on the whole word preserves this order, including equality, so every threshold comparison agrees, including punctual tests. Real thresholds follow by transfer through linear arithmetic.

The declaration names in this section omit the common namespace prefix `STL`, except for the shared lemma `Common.LinearArithmetic.forall_rat_implies_forall_real`, whose full name is given.

| Paper result | Lean source | Declarations |
| --- | --- | --- |
| Preservation under the EF game | [TemporalEF.lean](STL/TemporalEF.lean) | `TemporalEF.preserves`, `TemporalEF.preserves_at_zero` |
| Burst traces (`lem:stl-burst-traces`) | [Bursts.lean](STL/Intervals/Rational/Bursts.lean), [QueueProperties.lean](STL/Intervals/Rational/QueueProperties.lean), [Placement.lean](STL/Intervals/Rational/Placement.lean) | `RationalIntervals.queue`, `RationalIntervals.strictValid_queue`, `RationalIntervals.all_depart`, `RationalIntervals.queue_bounded`, `RationalIntervals.maximumLatency_good`, `RationalIntervals.not_maximumLatency_bad` |
| Indistinguishable burst traces (`lem:stl-burst-ef-pair`) | [CountBlocks.lean](STL/CountBlocks.lean), [Phase.lean](STL/Intervals/Rational/Phase.lean), [MetricLift.lean](STL/Intervals/Rational/MetricLift.lean) | `CountBlocks.indistinguishable_cuts`, `RationalIntervals.phase_EF`, `RationalIntervals.MetricLift.lift` |
| STL separation (`thm:maxlat-stl-separation`) | [Separation.lean](STL/Intervals/Rational/Separation.lean) | `RationalIntervals.countermodels`, `RationalIntervals.not_defines_maximumLatency_of_pos` |
| Real endpoints (`cor:maxlat-stl-real-endpoints`) | [Transfer.lean](Common/LinearArithmetic/Transfer.lean), [RationalUniform.lean](STL/Intervals/Real/RationalUniform.lean), [Separation.lean](STL/Intervals/Real/Separation.lean) | `Common.LinearArithmetic.forall_rat_implies_forall_real`, `RealIntervals.Expr.uniform_rational_countermodels`, `RealIntervals.Expr.real_countermodels`, `RealIntervals.not_defines_maximumLatency_of_pos` |

The delay set of each until is a finite Boolean combination of comparisons with nonnegative thresholds, which includes every interval. `StandardIntervals.not_defines_maximumLatency_of_pos` in [Separation.lean](STL/Intervals/Separation.lean) states the result for single intervals with explicit endpoints. The results hold under strict until, under non-strict until with the left operand on $[t,u)$, and under the convention that also requires the left operand at the witness time $u$.

As remarked in the paper, a formula defining maximum latency exists on these words when the delay set of an until may be any set of reals. This is `latencyFormulaFor_correct` and `exists_STL_defines_maximumLatency_all_conventions` in [Definability.lean](STL/ArbitraryDelays/Definability.lean). On cumulative count traces, which allow simultaneous events, the formalization also proves the separation for arbitrary delay sets and after any fixed pointwise transformation of the signal. These results are `no_STL_defines_maximumLatency_on_count_traces` and `no_pointwise_transformation_defines_maximumLatency_on_count_traces` in [CountSignals.lean](STL/CountSignals.lean).

## LHA, TA, and SWA

The LHA proof uses parameterized finite timed words in which all arrivals precede all departures. A word satisfies the latency bound when its arrival and departure parameter vectors are equal, and violates the bound when the vectors differ. Consequently, an automaton expressing maximum latency must have disjoint sets of boundary configurations of accepting runs for distinct parameters. 

Each accepting run determines a pair of finite edge sequences, before and after the boundary, and there are countably many such pairs because there are countably many edges. For each pair, the runs following it are given by finitely many affine comparisons on real witnesses, and the signs of these comparisons partition the witnesses into finitely many cells. With $d$ variables, a boundary configuration has $d+1$ real coordinates, and the proof uses $d+2$ timing parameters. On each cell the boundary configuration determines the parameters, so the rank bound places the parameter image of the cell in a closed hyperplane with empty interior. The countably many cells would then cover an open set of parameters by closed sets with empty interior, which contradicts the Baire category theorem.

We first prove the separation for invariant-free LHA. A language-preserving elimination of location invariants and scaling of observed time helps extend the result to the general LHA model and every positive latency bound. Subsequently, Timed and stopwatch automata inherit the separation being subclasses of LHA.

The following tables omit the common namespace prefix `LHA`.

| Paper result | Lean source | Declarations |
| --- | --- | --- |
| Linear hybrid automaton (`def:lha-model`) | [LinearHybridAutomata.lean](LHA/Core/LinearHybridAutomata.lean), [SegmentEncoding.lean](LHA/General/SegmentEncoding.lean), [CLRuns.lean](LHA/General/CLRuns.lean) | `Core.LinearHybridAutomaton`, `General.CLObservedRuns` |
| Latency of the parameterized words (`lem:lha-parameterized-latency`) | [PairedAntichain.lean](LHA/Core/PairedAntichain.lean), [StrictFoolingRelation.lean](LHA/Core/StrictFoolingRelation.lean), [ScheduleTrace.lean](LHA/Words/ScheduleTrace.lean) | `Core.crossing_rejects_both_crossed_suffixes`, `Words.scheduleTrace_maxLat_iff` |
| Separation of boundary configurations (`lem:lha-boundary-separation`) | [StrictFoolingRelation.lean](LHA/Core/StrictFoolingRelation.lean), [LHAMaxLatencyRecognizer.lean](LHA/Core/LHAMaxLatencyRecognizer.lean) | `Core.usefulConfigurations_nonempty`, `Core.usefulConfigurations_pairwise_disjoint` |
| Affine representation of accepting runs (`lem:lha-affine-run-representation`) | [AffineLHAEncoding.lean](LHA/Core/AffineLHAEncoding.lean), [ActualRunExtraction.lean](LHA/Core/ActualRunExtraction.lean) | `Core.affineRunValid_to_observedRuns`, `Core.lhaRuns_to_affineRunValid`, `Core.pairedRunValid_of_observedRuns` |
| Finite partition by signs (`lem:lha-sign-partition`) | [AffineFormulaCells.lean](LHA/Core/AffineFormulaCells.lean), [AffineLHAEncoding.lean](LHA/Core/AffineLHAEncoding.lean) | `Core.signCellDomain_open`, `Core.signCell_valid`, `Core.LHAEdgePair`, `Core.AffineRunCellIndex` |
| Dimension bound from boundary equality (`lem:lha-affine-dimension-bound`) | [CountableCellObstruction.lean](LHA/Core/CountableCellObstruction.lean) | `Core.constraintCell_ker_le`, `Core.constraintCell_input_rank_le_config_rank`, `Core.constraintCell_input_rank_le` |
| Maximum-latency separation for invariant-free LHA (`lem:swa-lha-preliminary-bound`) | [CountableCellObstruction.lean](LHA/Core/CountableCellObstruction.lean), [AffineFormulaCells.lean](LHA/Core/AffineFormulaCells.lean), [LHASeparation.lean](LHA/Core/LHASeparation.lean) | `Core.affine_range_in_closed_hyperplane`, `Core.no_countable_constraintCell_cover`, `Core.no_countable_finiteAffineRunRelation`, `Core.invariantFreeLHA_not_defines_pairedMaxLat` |
| Elimination of location invariants (`lem:lha-invariant-elimination`) | [FullRunEquivalence.lean](LHA/General/FullRunEquivalence.lean) | `General.normalization_full_language_equivalence` |
| Scaling observed time (`lem:lha-time-scaling`) | [TimeScaling.lean](LHA/General/TimeScaling.lean), [LHATimeScaling.lean](LHA/Core/LHATimeScaling.lean) | `General.CLAcceptsObserved_scale_iff`, `Core.maxLat_divide_iff`, `Core.invariantFreeLHA_not_defines_fixedMaxLat` |
| LHA separation (`thm:maxlat-strict-swa-lha-separation`) | [Separation.lean](LHA/General/Separation.lean) | `General.unrestrictedFiniteLHA_not_expresses_maxLat` |

The files in `LHA/General/` prove invariant elimination using Boolean invariant formulas, guards for open segments, subdivision of continuous transitions, and simulation of runs. The language-equivalence theorem allows consecutive continuous transitions or consecutive discrete transitions in both the original and the constructed automaton, as explained by the run semantics in the paper. In [InitialValuation.lean](LHA/General/InitialValuation.lean), `General.shifted_language_equivalence` proves that the substitution $\nu=z+v_0$ preserves the observed language for any fixed initial valuation.

The acceptance definitions `General.CLAcceptsObserved` and `General.CLAcceptsFrom` do not require the initial valuation to satisfy the invariant of the initial location. A run may leave it by a silent edge, which checks only the target invariant, or accept the empty word at once. The separation also holds when the initial invariant is required. If the initial valuation satisfies it, both semantics accept the same words. Otherwise the automaton accepts no word, including the empty word, which satisfies maximum latency.

| Consequence | Lean source | Declaration |
| --- | --- | --- |
| Cassez–Larsen LHA (`cor:lha-cassez-larsen`) | [Separation.lean](LHA/General/Separation.lean) | `General.cassezLarsen_not_expresses_maxLat` |
| Timed automata | [TimedWordDomains.lean](LHA/Core/TimedWordDomains.lean) | `Core.timedAutomaton_not_defines_weakMaxLat` |
| Standard stopwatch automata | [TimedWordDomains.lean](LHA/Core/TimedWordDomains.lean) | `Core.standardSWA_not_defines_weakMaxLat` |
| Cassez–Larsen stopwatch automata | [TimedWordDomains.lean](LHA/Core/TimedWordDomains.lean) | `Core.cassezLarsenSWA_not_defines_weakMaxLat` |
| The paper's $\mathrm{SWA}_\tau$ subclass | [Stopwatch.lean](LHA/General/Stopwatch.lean) | `General.stopwatchTau_not_expresses_maxLat` |
| Arbitrary fixed initial valuations | [InitialValuation.lean](LHA/General/InitialValuation.lean) | `General.arbitraryInitialLHA_not_expresses_maxLat` |

In `General.StopwatchTau`, variables have derivatives zero or one and may be reset to fixed nonnegative constants. Guards and invariants are Boolean linear formulas, and runs may contain silent transitions and unobservable delays. Because the counterexample timed words already have strictly increasing timestamps, the timed-word domain results also establish separation on valid finite traces that allow simultaneous events.
