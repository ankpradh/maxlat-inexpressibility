module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Fin
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Tactic.NormNum

/-!
# Maximum latency is not expressible in TPTL, MTL, STL, or linear hybrid automata

Maximum latency with bound `δ > 0` says that every arrival to a queue is
followed by its departure within `δ` time units, or equivalently that the
cumulative counts satisfy `a(t) ≤ d(t + δ)` at every time `t`.

This file states the main results of *On the Inexpressibility of Maximum
Latency in TPTL and LHA*.
-/

@[expose] public section

/-! ## Continuous-time TPTL and MTL -/

namespace Temporal

/-- Nonnegative dense time. -/
abbrev Time := {t : ℝ // 0 ≤ t}

namespace Time

instance : Zero Time := ⟨⟨0, le_rfl⟩⟩

/-- The elapsed real time from `s` to `t`. -/
def elapsed (s t : Time) : ℝ := (t : ℝ) - (s : ℝ)

end Time

/-- A signal, given by the set of propositions true at each time. -/
abbrev Trace (AP : Type*) := Time → Set AP

/-- Intervals with rational endpoints decorating MTL modalities. `none` is `+∞`. -/
structure RatInterval where
  lower : ℚ
  upper : Option ℚ
  lowerClosed : Bool
  upperClosed : Bool

namespace RatInterval

/-- Membership after embedding rational bounds into the real time domain. -/
def Mem (I : RatInterval) (d : ℝ) : Prop :=
  (if I.lowerClosed then (I.lower : ℝ) ≤ d else (I.lower : ℝ) < d) ∧
    match I.upper with
    | none => True
    | some u => if I.upperClosed then d ≤ (u : ℝ) else d < (u : ℝ)

end RatInterval

/-- Future Metric Temporal Logic with rational-bound intervals. -/
inductive MTL (AP : Type*) where
  | atom (p : AP)
  | and (φ ψ : MTL AP)
  | neg (φ : MTL AP)
  | until (φ : MTL AP) (I : RatInterval) (ψ : MTL AP)

namespace MTL

variable {AP : Type*}

/-- Continuous-time satisfaction with strict until. The witness and all
intermediate observations range over every nonnegative real time. -/
def Sat (κ : Trace AP) (t : Time) : MTL AP → Prop
  | .atom p => p ∈ κ t
  | .and φ ψ => Sat κ t φ ∧ Sat κ t ψ
  | .neg φ => ¬ Sat κ t φ
  | .until φ I ψ =>
      ∃ u : Time, t < u ∧ I.Mem (Time.elapsed t u) ∧ Sat κ u ψ ∧
        ∀ z : Time, t < z → z < u → Sat κ z φ

/-- Satisfaction at time zero. -/
def Holds (κ : Trace AP) (φ : MTL AP) : Prop := Sat κ 0 φ

end MTL

/-- Comparisons appearing in TPTL clock constraints. -/
inductive ClockCmp where
  | le | lt | eq | gt | ge

namespace ClockCmp

def Holds : ClockCmp → ℝ → ℚ → Prop
  | le, x, c => x ≤ (c : ℝ)
  | lt, x, c => x < (c : ℝ)
  | eq, x, c => x = (c : ℝ)
  | gt, x, c => x > (c : ℝ)
  | ge, x, c => x ≥ (c : ℝ)

end ClockCmp

/-- Future Timed Propositional Temporal Logic with freeze quantifiers
`reset x φ` and clock constraints comparing elapsed time with rationals. -/
inductive TPTL (AP Clock : Type*) where
  | atom (p : AP)
  | and (φ ψ : TPTL AP Clock)
  | neg (φ : TPTL AP Clock)
  | until (φ ψ : TPTL AP Clock)
  | clock (x : Clock) (op : ClockCmp) (c : ℚ)
  | reset (x : Clock) (φ : TPTL AP Clock)

namespace TPTL

variable {AP Clock : Type*} [DecidableEq Clock]

abbrev Valuation (Clock : Type*) := Clock → ℝ

/-- Continuous-time TPTL satisfaction with strict until. A valuation records
the absolute time of the most recent freeze of each clock. -/
def Sat (κ : Trace AP) (t : Time) (v : Valuation Clock) : TPTL AP Clock → Prop
  | .atom p => p ∈ κ t
  | .and φ ψ => Sat κ t v φ ∧ Sat κ t v ψ
  | .neg φ => ¬ Sat κ t v φ
  | .until φ ψ =>
      ∃ u : Time, t < u ∧ Sat κ u v ψ ∧
        ∀ z : Time, t < z → z < u → Sat κ z v φ
  | .clock x op c => op.Holds ((t : ℝ) - v x) c
  | .reset x φ => Sat κ t (Function.update v x (t : ℝ)) φ

/-- Satisfaction at time zero with every clock frozen at zero. -/
def Holds (κ : Trace AP) (φ : TPTL AP Clock) : Prop := Sat κ 0 (fun _ => 0) φ

end TPTL

namespace TPTL

variable {AP BP Clock : Type*} [DecidableEq Clock]

/-- The signal of propositions `p` defined by TPTL formulas `θ p`, each
evaluated with its clocks frozen at zero. -/
def definedSignal (θ : BP → TPTL AP Clock) (w : Trace AP) : Trace BP :=
  fun t => {p | Sat w t (fun _ => 0) (θ p)}

/-- Satisfaction with non-strict until, where the witness may be the current
time and the left operand is required on `[t, u)`. -/
def NonStrictSat (w : Trace AP) (t : Time) (v : Valuation Clock) :
    TPTL AP Clock → Prop
  | .atom p => p ∈ w t
  | .clock x op c => op.Holds ((t : ℝ) - v x) c
  | .neg φ => ¬ NonStrictSat w t v φ
  | .and φ ψ => NonStrictSat w t v φ ∧ NonStrictSat w t v ψ
  | .reset x φ => NonStrictSat w t (Function.update v x (t : ℝ)) φ
  | .until φ ψ => ∃ u : Time, t ≤ u ∧ NonStrictSat w u v ψ ∧
      ∀ z : Time, t ≤ z → z < u → NonStrictSat w z v φ

def NonStrictHolds (w : Trace AP) (φ : TPTL AP Clock) : Prop :=
  NonStrictSat w 0 (fun _ => 0) φ

def nonStrictDefinedSignal (θ : BP → TPTL AP Clock) (w : Trace AP) : Trace BP :=
  fun t => {p | NonStrictSat w t (fun _ => 0) (θ p)}

end TPTL

/-- A timed state sequence, given by nonempty convex intervals that cover the
nonnegative reals in temporal order, each carrying a set of propositions.
Singleton intervals are allowed. -/
structure TimedStateSequence (AP : Type*) where
  interval : ℕ → Set Time
  label : ℕ → Set AP
  nonempty : ∀ n, (interval n).Nonempty
  convex : ∀ n, (interval n).OrdConnected
  ordered : ∀ {i j}, i < j → ∀ {t u}, t ∈ interval i → u ∈ interval j → t < u
  covers : ∀ t, ∃ n, t ∈ interval n

namespace TimedStateSequence

variable {AP Clock : Type*}

def signal (κ : TimedStateSequence AP) : Trace AP :=
  fun t => {p | ∃ n, t ∈ κ.interval n ∧ p ∈ κ.label n}

variable [DecidableEq Clock]

/-- TPTL satisfaction read directly off the interval presentation. -/
def Sat (κ : TimedStateSequence AP) (t : Time) (η : TPTL.Valuation Clock) :
    TPTL AP Clock → Prop
  | .atom p => ∃ n, t ∈ κ.interval n ∧ p ∈ κ.label n
  | .neg φ => ¬ κ.Sat t η φ
  | .and φ ψ => κ.Sat t η φ ∧ κ.Sat t η ψ
  | .until φ ψ => ∃ u : Time, t < u ∧ κ.Sat u η ψ ∧
      ∀ z : Time, t < z → z < u → κ.Sat z η φ
  | .clock x op c => op.Holds ((t : ℝ) - η x) c
  | .reset x φ => κ.Sat t (Function.update η x (t : ℝ)) φ

def Holds (κ : TimedStateSequence AP) (φ : TPTL AP Clock) : Prop :=
  κ.Sat 0 (fun _ => 0) φ

def NonStrictSat (κ : TimedStateSequence AP) (t : Time)
    (η : TPTL.Valuation Clock) : TPTL AP Clock → Prop
  | .atom p => ∃ n, t ∈ κ.interval n ∧ p ∈ κ.label n
  | .neg φ => ¬ κ.NonStrictSat t η φ
  | .and φ ψ => κ.NonStrictSat t η φ ∧ κ.NonStrictSat t η ψ
  | .until φ ψ => ∃ u : Time, t ≤ u ∧ κ.NonStrictSat u η ψ ∧
      ∀ z : Time, t ≤ z → z < u → κ.NonStrictSat z η φ
  | .clock x op c => op.Holds ((t : ℝ) - η x) c
  | .reset x φ => κ.NonStrictSat t (Function.update η x (t : ℝ)) φ

def NonStrictHolds (κ : TimedStateSequence AP) (φ : TPTL AP Clock) : Prop :=
  κ.NonStrictSat 0 (fun _ => 0) φ

end TimedStateSequence

namespace TwoBlockTime
namespace Phase

/-- The two atomic propositions, true exactly at arrival and departure events. -/
inductive QueueAtom where
  | arrival | departure

end Phase
end TwoBlockTime

namespace TPTLQueues

open TwoBlockTime

noncomputable section

/-- A valid queue trace. Arrivals and departures are enumerated in strictly
increasing order, no arrival coincides with a departure, the `n`th departure
is not before the `n`th arrival, and only finitely many events occur in any
bounded interval. No bound on queue occupancy is imposed. -/
structure Queue where
  arrival : ℕ → Time
  departure : ℕ → Time
  arrival_strict : StrictMono arrival
  departure_strict : StrictMono departure
  distinct : ∀ n m, arrival n ≠ departure m
  causal : ∀ n, arrival n ≤ departure n
  locallyFinite : ∀ H : ℝ, ∃ N : ℕ, ∀ n, N ≤ n →
    H < (arrival n : ℝ) ∧ H < (departure n : ℝ)

/-- The signal in which `arrival` and `departure` hold exactly at event times. -/
def Queue.signal (Q : Queue) : Trace Phase.QueueAtom := fun t p =>
  match p with
  | .arrival => ∃ n, Q.arrival n = t
  | .departure => ∃ n, Q.departure n = t

/-- Maximum latency, stated per packet with the `n`th departure matched to the
`n`th arrival as in a FIFO queue. -/
def Queue.MaxLatency (Q : Queue) (δ : ℝ) : Prop :=
  ∀ n, (Q.departure n : ℝ) ≤ (Q.arrival n : ℝ) + δ

def sequenceCount (f : ℕ → Time)
    (hf : ∀ t : Time, ∃ n, t < f n) (t : Time) : ℕ := Nat.find (hf t)

/-- The number of arrivals at or before `t`. -/
def Queue.arrivalCount (Q : Queue) (t : Time) : ℕ :=
  sequenceCount Q.arrival (fun u => by
    obtain ⟨N, hN⟩ := Q.locallyFinite u
    exact ⟨N, (hN N le_rfl).1⟩) t

/-- The number of departures at or before `t`. -/
def Queue.departureCount (Q : Queue) (t : Time) : ℕ :=
  sequenceCount Q.departure (fun u => by
    obtain ⟨N, hN⟩ := Q.locallyFinite u
    exact ⟨N, (hN N le_rfl).2⟩) t

end
end TPTLQueues

namespace MTL

/-- MTL satisfaction with non-strict until. -/
def NonStrictSat (w : Trace AP) (t : Time) : MTL AP → Prop
  | .atom p => p ∈ w t
  | .neg φ => ¬ NonStrictSat w t φ
  | .and φ ψ => NonStrictSat w t φ ∧ NonStrictSat w t ψ
  | .until φ I ψ =>
      ∃ u : Time, t ≤ u ∧ I.Mem (Time.elapsed t u) ∧ NonStrictSat w u ψ ∧
        ∀ v : Time, t ≤ v → v < u → NonStrictSat w v φ

def NonStrictHolds (w : Trace AP) (φ : MTL AP) : Prop :=
  NonStrictSat w 0 φ

end MTL

end Temporal

/-! ## Cumulative counts -/

namespace Common.Queue

noncomputable section

abbrev Time := ℝ

inductive Event where
  | arrival
  | departure
  deriving DecidableEq

/-- Arrival and departure counts on the real timeline. -/
structure Trace where
  count : Event → Time → ℕ

def arrivals (w : Trace) : Time → ℕ := w.count .arrival
def departures (w : Trace) : Time → ℕ := w.count .departure

/-- A count is locally constant immediately to the right of each time. -/
def RightStable (c : Time → ℕ) : Prop :=
  ∀ t, ∃ ε, 0 < ε ∧ ∀ u, t ≤ u → u < t + ε → c u = c t

/-- A monotone, right-continuous count. -/
def IsClock (c : Time → ℕ) : Prop := Monotone c ∧ RightStable c

/-- The departure count reaches `n` by `deadline`. -/
def ReachesBy (d : Time → ℕ) (n : ℕ) (deadline : Time) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ deadline ∧ n ≤ d u

/-- Every arrival counted at time `t` departs by time `t + δ`. -/
def MaxLat (w : Trace) (δ : Time) : Prop :=
  ∀ t, 0 ≤ t → ReachesBy (departures w) (arrivals w t) (t + δ)

end
end Common.Queue

/-! ## Boolean STL over count signals -/

namespace STL

open Common.Queue

noncomputable section

/-- A signal with values (arrival count, departure count). -/
abbrev Signal := ℝ → ℝ × ℝ

/-- Atomic predicates are arbitrary predicates on the current pair of values. -/
abbrev Predicate := (ℝ × ℝ) → Prop

/-- Strict until, non-strict until with the left operand on `[t, u)`, and
non-strict until with the left operand on `[t, u]`. -/
inductive UntilConvention where
  | strict
  | halfOpen
  | closed

def witnessOrder : UntilConvention → ℝ → ℝ → Prop
  | .strict, t, u => t < u
  | .halfOpen, t, u => t ≤ u
  | .closed, t, u => t ≤ u

def intermediate : UntilConvention → ℝ → ℝ → ℝ → Prop
  | .strict, t, u, v => t < v ∧ v < u
  | .halfOpen, t, u, v => t ≤ v ∧ v < u
  | .closed, t, u, v => t ≤ v ∧ v ≤ u

/-- Boolean STL formulas. The delay set of an until may be any set of reals. -/
inductive Formula where
  | atom (p : Predicate)
  | top
  | neg (φ : Formula)
  | and (φ ψ : Formula)
  | until (I : Set ℝ) (φ ψ : Formula)

/-- Continuous-time satisfaction over nonnegative times. -/
def sat (convention : UntilConvention) (signal : Signal) : Formula → ℝ → Prop
  | .atom p, t => p (signal t)
  | .top, _ => True
  | .neg φ, t => ¬ sat convention signal φ t
  | .and φ ψ, t => sat convention signal φ t ∧ sat convention signal ψ t
  | .until I φ ψ, t =>
      ∃ u, 0 ≤ u ∧ witnessOrder convention t u ∧ u - t ∈ I ∧
        sat convention signal ψ u ∧
        ∀ v, 0 ≤ v → intermediate convention t u v → sat convention signal φ v

/-- A finite list of timestamped events. Repeated timestamps are simultaneous
occurrences. -/
abbrev Word := List (ℝ × Event)

def Timed (w : Word) : Prop :=
  (∀ q ∈ w, 0 ≤ q.1) ∧ w.Pairwise (fun q q' => q.1 ≤ q'.1)

/-- The number of events of kind `e` at or before `t`. -/
def count (w : Word) (e : Event) (t : ℝ) : ℕ :=
  (w.filter fun q => decide (q.2 = e ∧ q.1 ≤ t)).length

def signal (w : Word) (t : ℝ) : ℝ × ℝ :=
  ((count w .arrival t : ℝ), (count w .departure t : ℝ))

/-- Nonnegative sorted timestamps, and departures never exceed arrivals. -/
def Valid (w : Word) : Prop :=
  Timed w ∧ ∀ t, 0 ≤ t → count w .departure t ≤ count w .arrival t

def MaximumLatency (Δ : ℝ) (w : Word) : Prop :=
  ∀ t, 0 ≤ t → count w .arrival t ≤ count w .departure (t + Δ)

def EveryArrivalDeparts (w : Word) : Prop :=
  ∀ t, 0 ≤ t → ∃ u, t ≤ u ∧ count w .arrival t ≤ count w .departure u

/-- Cumulative counts that are monotone, right-continuous, zero before time
zero, and with departures never exceeding arrivals. The number of events is
not bounded. -/
structure CountTrace where
  count : Event → ℝ → ℕ
  clocks : ∀ e, IsClock (count e)
  beforeZero : ∀ e t, t < 0 → count e t = 0
  queueValid : ∀ t, 0 ≤ t → count .departure t ≤ count .arrival t

def CountTrace.signal (w : CountTrace) (t : ℝ) : ℝ × ℝ :=
  ((w.count .arrival t : ℝ), (w.count .departure t : ℝ))

def CountTrace.maximumLatency (w : CountTrace) (Δ : ℝ) : Prop :=
  ∀ t, 0 ≤ t → w.count .arrival t ≤ w.count .departure (t + Δ)

def ExpressesOnCountTraces (convention : UntilConvention) (Δ : ℝ) (φ : Formula) : Prop :=
  ∀ w : CountTrace,
    sat convention w.signal φ 0 ↔ w.maximumLatency Δ

/-- Every pair of successive event positions has strictly increasing time.
This excludes ties between arrivals and departures as well as within either event type. -/
def StrictTimed (w : Word) : Prop :=
  (∀ q ∈ w, 0 ≤ q.1) ∧ w.Pairwise (fun q q' => q.1 < q'.1)

/-- A valid queue word whose event times are globally strict. -/
def StrictValid (w : Word) : Prop := StrictTimed w ∧ Valid w

/-- A definition of maximum latency on the strict finite-word domain. -/
def ExpressesOnStrictWords (c : UntilConvention) (Δ : ℝ) (φ : Formula) : Prop :=
  ∀ w : Word, StrictValid w →
    (sat c (signal w) φ 0 ↔ MaximumLatency Δ w)

namespace TemporalEF

def delays : Formula → List (Set ℝ)
  | .atom _ | .top => []
  | .neg φ => delays φ
  | .and φ ψ => delays φ ++ delays ψ
  | .until I φ ψ => I :: (delays φ ++ delays ψ)

end TemporalEF

namespace RealIntervals

inductive RealSet : Set ℝ → Prop
  | lt (a : ℝ) (ha : 0 ≤ a) : RealSet (Set.Iio a)
  | eq (a : ℝ) (ha : 0 ≤ a) : RealSet {a}
  | compl {I} : RealSet I → RealSet Iᶜ
  | inter {I J} : RealSet I → RealSet J → RealSet (I ∩ J)

/-- Every delay constraint is a finite Boolean combination of real thresholds. -/
def UsesIntervals (φ : STL.Formula) : Prop :=
  ∀ I ∈ STL.TemporalEF.delays φ, RealSet I

end RealIntervals

end
end STL

/-! ## Linear hybrid automata -/

namespace LHA.Core

open Common.Queue

noncomputable section

abbrev LHValuation (Var : Type) := Var → ℝ

structure LinearExpression (Var : Type) where
  coefficient : Var → ℝ

def LinearExpression.eval [Fintype Var]
    (e : LinearExpression Var) (v : LHValuation Var) : ℝ :=
  Finset.univ.sum fun x => e.coefficient x * v x

/-- Arbitrary Boolean combinations of linear comparisons with real constants. -/
inductive LinearConstraint (Var : Type) where
  | truth
  | lt (e : LinearExpression Var) (c : ℝ)
  | eq (e : LinearExpression Var) (c : ℝ)
  | gt (e : LinearExpression Var) (c : ℝ)
  | not (p : LinearConstraint Var)
  | and (p q : LinearConstraint Var)
  | or (p q : LinearConstraint Var)

def LinearConstraint.eval [Fintype Var] (v : LHValuation Var) :
    LinearConstraint Var → Prop
  | .truth => True
  | .lt e c => e.eval v < c
  | .eq e c => e.eval v = c
  | .gt e c => c < e.eval v
  | .not p => ¬ p.eval v
  | .and p q => p.eval v ∧ q.eval v
  | .or p q => p.eval v ∨ q.eval v

/-- An affine assignment `v ↦ M v + b`. -/
structure LinearAssignment (Var : Type) where
  matrix : Var → Var → ℝ
  offset : Var → ℝ

def LinearAssignment.apply [Fintype Var]
    (a : LinearAssignment Var) (v : LHValuation Var) : LHValuation Var :=
  fun x => (Finset.univ.sum fun y => a.matrix x y * v y) + a.offset x

/-- An edge with a guard, an optional visible label, and an affine assignment.
Edges labelled `none` are silent. -/
structure LHAEdge (Loc Var Label : Type) where
  source : Loc
  guard : LinearConstraint Var
  label : Option Label
  assignment : LinearAssignment Var
  target : Loc

/-- A nondeterministic linear hybrid automaton with real coefficients. Each
variable evolves at a rate chosen within a bounded interval in each location,
and time spent in unobservable locations does not appear in the timed word. -/
structure LinearHybridAutomaton
    (Loc Var Label EdgeId : Type) [Fintype Var] where
  initial : Loc
  accepting : Loc → Prop
  observable : Loc → Bool
  invariant : Loc → LinearConstraint Var
  lowerRate : Loc → Var → ℝ
  upperRate : Loc → Var → ℝ
  rateBounds : ∀ q x, lowerRate q x ≤ upperRate q x
  edge : EdgeId → LHAEdge Loc Var Label

structure LHAConfig (Loc Var : Type) where
  location : Loc
  valuation : LHValuation Var

def lhaZeroValuation : LHValuation Var := fun _ => 0

def advanceAtSlope (v slope : LHValuation Var) (d : ℝ) : LHValuation Var :=
  fun x => v x + slope x * d

def AdmissibleSlope [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (slope : LHValuation Var) : Prop :=
  ∀ x, A.lowerRate q x ≤ slope x ∧
    slope x ≤ A.upperRate q x

/-- A delay of duration `d` at a constant admissible slope, during which the
location invariant holds throughout. -/
def LHAContinuous [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (v : LHValuation Var) (d : ℝ)
    (slope : LHValuation Var) : Prop :=
  0 ≤ d ∧ AdmissibleSlope A q slope ∧
    ∀ u, 0 ≤ u → u ≤ d →
      (A.invariant q).eval (advanceAtSlope v slope u)

structure AbsoluteTimedAction (Label : Type) where
  time : ℝ
  label : Label

/-- A finite timed word with absolute timestamps. -/
abbrev AbsoluteTimedWord (Label : Type) := List (AbsoluteTimedAction Label)

end
end LHA.Core

namespace Common.Labels

inductive QueueLabel where
  | arrival
  | departure
  deriving DecidableEq

end Common.Labels

namespace LHA.Words

noncomputable section

def StrictSchedule {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ ⦃i j⦄, i < j → s i < s j

end

open Common.Queue

noncomputable section

def scheduleCount {n : ℕ} (s : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => s i ≤ t).card

/-- The cumulative counts of arrivals at times `arr` and departures at `dep`. -/
def scheduleTrace {n : ℕ} (arr dep : Fin n → ℝ) : Trace where
  count
    | .arrival => scheduleCount arr
    | .departure => scheduleCount dep

end
end LHA.Words

namespace LHA.Core

open Common.Labels

noncomputable section

def absoluteSchedule {n : ℕ} (s : Fin n → ℝ) (label : QueueLabel) :
    AbsoluteTimedWord QueueLabel :=
  List.ofFn fun i => ⟨s i, label⟩

/-- The timed word with arrivals at `arr` followed by departures at `dep`. -/
def absoluteQueueWord {n : ℕ} (arr dep : Fin n → ℝ) :
    AbsoluteTimedWord QueueLabel :=
  absoluteSchedule arr .arrival ++ absoluteSchedule dep .departure

end
end LHA.Core

namespace LHA.General

open LHA.Core

noncomputable section

/-! The Cassez–Larsen syntax, with integer coefficients and constants. -/

structure CLExpression (Var : Type) where
  coefficient : Var → ℤ

def CLExpression.toReal (e : CLExpression Var) : LinearExpression Var :=
  ⟨fun x => (e.coefficient x : ℝ)⟩

inductive CLConstraint (Var : Type) where
  | truth
  | lt (e : CLExpression Var) (c : ℕ)
  | eq (e : CLExpression Var) (c : ℕ)
  | gt (e : CLExpression Var) (c : ℕ)
  | not (p : CLConstraint Var)
  | and (p q : CLConstraint Var)
  | or (p q : CLConstraint Var)

def CLConstraint.toReal : CLConstraint Var → LinearConstraint Var
  | .truth => .truth
  | .lt e c => .lt e.toReal (c : ℝ)
  | .eq e c => .eq e.toReal (c : ℝ)
  | .gt e c => .gt e.toReal (c : ℝ)
  | .not p => .not p.toReal
  | .and p q => .and p.toReal q.toReal
  | .or p q => .or p.toReal q.toReal

structure CLAssignment (Var : Type) where
  matrix : Var → Var → ℤ
  offset : Var → ℤ

def CLAssignment.toReal (a : CLAssignment Var) : LinearAssignment Var where
  matrix := fun x y => (a.matrix x y : ℝ)
  offset := fun x => (a.offset x : ℝ)

structure CLEdge (Loc Var Label : Type) where
  source : Loc
  guard : CLConstraint Var
  label : Option Label
  assignment : CLAssignment Var
  target : Loc

structure CLAutomaton (Loc Var Label EdgeId : Type)
    [Fintype Loc] [Fintype Var] [Fintype Label] [Fintype EdgeId] where
  initial : Loc
  accepting : Loc → Prop
  observable : Loc → Bool
  invariant : Loc → CLConstraint Var
  lowerRate : Loc → Var → ℤ
  upperRate : Loc → Var → ℤ
  rateBounds : ∀ q x, lowerRate q x ≤ upperRate q x
  edge : EdgeId → CLEdge Loc Var Label

def CLAutomaton.toReal [Fintype Loc] [Fintype Var]
    [Fintype Label] [Fintype EdgeId]
    (A : CLAutomaton Loc Var Label EdgeId) :
    LinearHybridAutomaton Loc Var Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := A.observable
  invariant := fun q => (A.invariant q).toReal
  lowerRate := fun q x => (A.lowerRate q x : ℝ)
  upperRate := fun q x => (A.upperRate q x : ℝ)
  rateBounds := fun q x => Int.cast_mono (A.rateBounds q x)
  edge := fun e =>
    { source := (A.edge e).source
      guard := (A.edge e).guard.toReal
      label := (A.edge e).label
      assignment := (A.edge e).assignment.toReal
      target := (A.edge e).target }

/-- A discrete transition along edge `e`, checking its guard and the target
invariant. -/
def CLDiscrete [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (e : EdgeId) (c c' : LHAConfig Loc Var) : Prop :=
  (A.edge e).source = c.location ∧
  (A.edge e).guard.eval c.valuation ∧
  c'.location = (A.edge e).target ∧
  c'.valuation = (A.edge e).assignment.apply c.valuation ∧
  (A.invariant c'.location).eval c'.valuation

def observedDelay [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (duration : ℝ) : ℝ :=
  if A.observable q then duration else 0

/-- Finite runs reading a timed word from observed time `t` to `t'`. Delays
and discrete transitions alternate freely, silent edges consume no letter,
and delays in unobservable locations do not advance observed time. -/
inductive CLObservedRuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHAConfig Loc Var → ℝ → AbsoluteTimedWord Label →
      LHAConfig Loc Var → ℝ → Prop
  | nil (c) (t) : CLObservedRuns A c t [] c t
  | flow {c c' t t' w} (duration : ℝ) (slope : LHValuation Var) :
      LHAContinuous A c.location c.valuation duration slope →
      CLObservedRuns A
        ⟨c.location, advanceAtSlope c.valuation slope duration⟩
        (t + observedDelay A c.location duration) w c' t' →
      CLObservedRuns A c t w c' t'
  | silent {c c₁ c₂ t t' w} (e : EdgeId) :
      CLDiscrete A e c c₁ → (A.edge e).label = none →
      CLObservedRuns A c₁ t w c₂ t' → CLObservedRuns A c t w c₂ t'
  | visible {c c₁ c₂ t t' w a} (e : EdgeId) :
      CLDiscrete A e c c₁ → (A.edge e).label = some a →
      CLObservedRuns A c₁ t w c₂ t' →
      CLObservedRuns A c t (⟨t, a⟩ :: w) c₂ t'

/-- Acceptance from the initial location with every variable at zero. -/
def CLAcceptsObserved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ c t, CLObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0 w c t ∧
    A.accepting c.location

end

open LHA.Core LHA.Words Common.Queue
open Common.Labels

noncomputable section

local instance instFintypeQueueLabel : Fintype QueueLabel :=
  ⟨{.arrival, .departure}, by intro a; cases a <;> simp⟩

/-- `A` accepts exactly the words satisfying maximum latency among the words
whose `n` arrivals, at strictly increasing nonnegative times, all precede
their `n` departures, also at strictly increasing times. -/
def DefinesCLStrictScheduleMaxLat [Fintype Var]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (δ : ℝ) : Prop :=
  ∀ n (arr dep : Fin n → ℝ),
    StrictSchedule arr → StrictSchedule dep →
    (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
    (∀ i j, arr i < dep j) →
    (CLAcceptsObserved A (absoluteQueueWord arr dep) ↔
      MaxLat (scheduleTrace arr dep) δ)

end

open LHA.Core Common.Labels

noncomputable section

/-- Acceptance from the initial location with initial valuation `v0`. -/
def CLAcceptsFrom [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ c t, CLObservedRuns A ⟨A.initial, v0⟩ 0 w c t ∧ A.accepting c.location

/-- Stopwatch automata as a subclass of LHA. Every variable has rate zero or
one in each location, and each edge either keeps a variable or resets it to
a fixed nonnegative constant. -/
structure StopwatchTau (Loc Var Label EdgeId : Type) [Fintype Var] where
  toLHA : LinearHybridAutomaton Loc Var Label EdgeId
  running : Loc → Var → Bool
  lower : ∀ q x, toLHA.lowerRate q x = if running q x then 1 else 0
  upper : ∀ q x, toLHA.upperRate q x = if running q x then 1 else 0
  resets : EdgeId → Var → Bool
  resetValue : EdgeId → Var → ℝ
  resetNonnegative : ∀ e x, 0 ≤ resetValue e x
  assignment : ∀ e v x,
    (toLHA.edge e).assignment.apply v x =
      if resets e x then resetValue e x else v x

end
end LHA.General

/-! ## Main results -/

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
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ := by
  sorry

/-- The same separation under non-strict until. -/
theorem tptl_nonStrict_not_expresses_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔
        ∀ t : Time, Q.arrivalCount t ≤
          Q.departureCount ⟨(t : ℝ) + δ, add_nonneg t.property hδ.le⟩ := by
  sorry

/-- The TPTL separation with maximum latency stated per packet. -/
theorem tptl_not_expresses_perPacket_maxLatency {Clock : Type*} [DecidableEq Clock]
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.Holds Q.signal φ ↔ Q.MaxLatency δ := by
  sorry

theorem tptl_nonStrict_not_expresses_perPacket_maxLatency {Clock : Type*}
    [DecidableEq Clock] {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL TwoBlockTime.Phase.QueueAtom Clock,
      ∀ Q : Queue, TPTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ := by
  sorry

/-- The separation persists when the propositions of the formula are
themselves defined by TPTL formulas over arrivals and departures. -/
theorem tptl_not_expresses_maxLatency_under_tptl_definitions
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.Holds (TPTL.definedSignal θ Q.signal) φ ↔ Q.MaxLatency δ := by
  sorry

theorem tptl_nonStrict_not_expresses_maxLatency_under_tptl_definitions
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      TPTL.NonStrictHolds (TPTL.nonStrictDefinedSignal θ Q.signal) φ ↔
        Q.MaxLatency δ := by
  sorry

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
      (E Q).Holds φ ↔ Q.MaxLatency δ := by
  sorry

theorem tptl_nonStrict_not_expresses_maxLatency_under_interval_encoding
    {AP Clock DefinitionClock : Type*}
    [DecidableEq Clock] [DecidableEq DefinitionClock]
    (θ : AP → TPTL TwoBlockTime.Phase.QueueAtom DefinitionClock)
    (E : Queue → TimedStateSequence AP)
    (hE : ∀ Q, (E Q).signal = TPTL.nonStrictDefinedSignal θ Q.signal)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : TPTL AP Clock, ∀ Q : Queue,
      (E Q).NonStrictHolds φ ↔ Q.MaxLatency δ := by
  sorry

/-- No continuous-time MTL formula with rational interval endpoints defines
maximum latency on valid queue traces. -/
theorem mtl_not_expresses_maxLatency {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : Queue, MTL.Holds Q.signal φ ↔ Q.MaxLatency δ := by
  sorry

theorem mtl_nonStrict_not_expresses_maxLatency {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : Queue, MTL.NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ := by
  sorry

/-- No Boolean STL formula over the cumulative arrival and departure counts
defines maximum latency, under any of the three until conventions. -/
theorem stl_not_expresses_maxLatency
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, STL.ExpressesOnCountTraces convention Δ φ := by
  sorry

/-- The STL separation after any fixed pointwise transformation of the
count signal. -/
theorem stl_not_expresses_maxLatency_after_pointwise_transformation
    (g : (ℝ × ℝ) → ℝ × ℝ) (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w : STL.CountTrace,
      STL.sat convention (fun t => g (w.signal t)) φ 0 ↔ w.maximumLatency Δ := by
  sorry

/-- The STL separation on finite valid event lists in which every arrival
eventually departs. -/
theorem stl_not_expresses_maxLatency_on_finite_words
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w : STL.Word, STL.Valid w → STL.EveryArrivalDeparts w →
      (STL.sat convention (STL.signal w) φ 0 ↔ STL.MaximumLatency Δ w) := by
  sorry

/-- Real interval constraints do not define maximum latency on finite valid
words with strictly increasing timestamps. -/
theorem stl_intervals_not_expresses_maxLatency_on_strict_words
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, STL.RealIntervals.UsesIntervals φ ∧
      STL.ExpressesOnStrictWords convention Δ φ := by
  sorry

/-- The interval separation persists when all events occur before `3 * Δ`
and every arrival eventually departs. -/
theorem stl_intervals_not_expresses_maxLatency_on_bounded_strict_words
    (convention : STL.UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ : STL.Formula, STL.RealIntervals.UsesIntervals φ ∧
      ∀ w : STL.Word, STL.StrictValid w → STL.EveryArrivalDeparts w →
        (∀ e ∈ w, e.1 < 3 * Δ) →
        (STL.sat convention (STL.signal w) φ 0 ↔ STL.MaximumLatency Δ w) := by
  sorry

open LHA.Core LHA.General Common.Labels

/-- No linear hybrid automaton with finitely many locations and variables
and countably many edges accepts exactly the maximum-latency words among
finite timed words in which all arrivals precede all departures. -/
theorem lha_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A δ := by
  sorry

/-- The LHA separation for any fixed initial valuation. -/
theorem lha_not_expresses_maxLatency_from_initial_valuation {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [DecidableEq Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (v0 : LHValuation Var)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ (∀ n (arr dep : Fin n → ℝ),
      LHA.Words.StrictSchedule arr → LHA.Words.StrictSchedule dep →
      (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) → (∀ i j, arr i < dep j) →
      (CLAcceptsFrom A v0 (absoluteQueueWord arr dep) ↔
        Common.Queue.MaxLat (LHA.Words.scheduleTrace arr dep) δ)) := by
  sorry

attribute [local instance] LHA.General.instFintypeQueueLabel in
/-- The LHA separation for the integer-coefficient Cassez–Larsen syntax. -/
theorem cassezLarsen_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Fintype EdgeId]
    (A : CLAutomaton Loc Var QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toReal δ := by
  sorry

/-- The separation for stopwatch automata, and hence for timed automata. -/
theorem stopwatch_not_expresses_maxLatency {Loc Var EdgeId : Type}
    [Fintype Loc] [Fintype Var] [Countable EdgeId]
    (A : StopwatchTau Loc Var QueueLabel EdgeId) (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesCLStrictScheduleMaxLat A.toLHA δ := by
  sorry

end MaxLatInexpressibility
