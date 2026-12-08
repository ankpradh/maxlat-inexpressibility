# Lean proofs of maximum-latency inexpressibility

This artifact accompanies the paper: **[On the Inexpressibility of Maximum Latency in TPTL and LHA](https://arxiv.org/abs/2612.08143)** and formalizes the three inexpressibility results with corresponding consequences for Metric Temporal Logic (MTL), Timed Automata (TA), and Stopwatch Automata (SWA).

For a valid queue trace, let $a(t)$ and $d(t)$ be the cumulative arrival and departure counts, including events at time $t$. Maximum latency with bound $\Delta>0$ is the condition

$$
\forall t\geq0,\qquad a(t)\leq d(t+\Delta).
$$

Equivalently, every arrival has a corresponding departure within $\Delta$ time units.

## Results

The formalization establishes the following for every positive real latency bound.

- **TPTL and MTL.** Future Timed Propositional Temporal Logic (TPTL) with rational clock constants cannot express maximum latency under continuous-time semantics. This holds for strict and non-strict until. A translation from MTL to TPTL gives the same separation for future MTL with rational interval endpoints.
- **STL.** Boolean Signal Temporal Logic (STL) over cumulative arrival and departure counts cannot express maximum latency on finite traces with strictly increasing timestamps, even with arbitrary atomic predicates on the pair of counts and intervals with arbitrary real endpoints.
- **LHA, TA, and SWA.** Nondeterministic Linear Hybrid Automata (LHA) with bounded rate intervals, affine assignments, and invariants given by arbitrary Boolean combinations of linear comparisons cannot express maximum latency over finite timed words. Silent transitions and unobservable delays are permitted. The separation extends to timed and stopwatch automata by inclusion in LHA, including the Cassez–Larsen model. Any fixed initial valuation is allowed.

Use [THEOREMS.md](THEOREMS.md) to identify the Lean declarations corresponding to the paper's definitions and results.

## Checking the proofs

The required Lean version is **4.35.0**.

From this directory, run:

```sh
lake build
```

Lake resolves mathlib's dependencies and builds every proof module in dependency order. The mathlib revision is pinned in `lakefile.toml` with the [Main.lean](Main.lean) importing the principal results and printing their axiom dependencies.

The proofs use Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

### Challenge and solution

[Challenge.lean](Challenge.lean) file states the main results using only Mathlib, restating each definition they need under the original names, and [Solution.lean](Solution.lean) proves them from the formalization. You can run `lake comparator` to check that the two agree.

## Source files

| Directory | Contents |
| --- | --- |
| `Common/` | Cumulative counts, finite schedule counts, event labels, finite colouring, and linear-arithmetic quantifier elimination. |
| `TPTL/` | Continuous-time semantics, EF games, periodic traces, interval representations, proposition substitution, and the MTL translation. |
| `STL/` | Semantics, finite queue words, count traces, agreement on atomic predicates, and separation proofs. |
| `STL/Intervals/` | Explicit real intervals, delay-set admissibility, and interval separation on strict finite words. |
| `STL/ArbitraryDelays/` | Formulas for arbitrary delay sets on strict finite words. |
| `LHA/Words/` | Parameterized arrival and departure times and their cumulative counts. |
| `LHA/Core/` | The boundary-configuration argument for invariant-free LHA and its timed and stopwatch automata consequences. |
| `LHA/General/` | Elimination of Boolean linear invariants, preservation of observed languages, time scaling, and the general LHA separation. |

`LHA/Automata.lean` defines the timed and stopwatch automata used in the
subclass results.

`Main.lean` imports the principal results.
