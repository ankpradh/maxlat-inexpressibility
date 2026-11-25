module

public import Common.Queue

/-!
# Timed and stopwatch automata

Finite executions are presented using delay words.  An action `(d, a)` means
that `d ≥ 0` time units elapse and then label `a` is taken.  This is equivalent
to the usual nondecreasing absolute-timestamp presentation.

Timed clocks have rate one, and stopwatches have location-dependent rate zero or one.
-/

@[expose] public section

namespace LHA.Automata

open Common.Queue

noncomputable section

abbrev ClockValuation (Clock : Type) := Clock → Time

structure TimedAction (Label : Type) where
  delay : Time
  nonnegative : 0 ≤ delay
  label : Label

abbrev TimedWord (Label : Type) := List (TimedAction Label)

def advance (v : ClockValuation Clock) (d : Time) : ClockValuation Clock :=
  fun x => v x + d

def advanceAtRate (rate : Clock → Bool) (v : ClockValuation Clock) (d : Time) :
    ClockValuation Clock :=
  fun x => v x + if rate x then d else 0

def reset (resets : Clock → Bool) (v : ClockValuation Clock) :
    ClockValuation Clock :=
  fun x => if resets x then 0 else v x

inductive ClockConstraint (Clock : Type) where
  | top
  | leConst (x : Clock) (c : Time)
  | ltConst (x : Clock) (c : Time)
  | constLe (c : Time) (x : Clock)
  | constLt (c : Time) (x : Clock)
  | diffLe (x y : Clock) (c : Time)
  | not (g : ClockConstraint Clock)
  | and (g h : ClockConstraint Clock)

def ClockConstraint.eval (v : ClockValuation Clock) :
    ClockConstraint Clock → Prop
  | .top => True
  | .leConst x c => v x ≤ c
  | .ltConst x c => v x < c
  | .constLe c x => c ≤ v x
  | .constLt c x => c < v x
  | .diffLe x y c => v x - v y ≤ c
  | .not g => ¬ g.eval v
  | .and g h => g.eval v ∧ h.eval v

/-! ## Timed automata -/

structure TimedEdge (Loc Clock Label : Type) where
  source : Loc
  label : Label
  guard : ClockConstraint Clock
  resets : Clock → Bool
  target : Loc

structure TimedAutomaton (Loc Clock Label EdgeId : Type) where
  initial : Loc
  accepting : Loc → Prop
  invariant : Loc → ClockConstraint Clock
  edge : EdgeId → TimedEdge Loc Clock Label

structure TimedConfig (Loc Clock : Type) where
  location : Loc
  valuation : ClockValuation Clock

def zeroValuation : ClockValuation Clock := fun _ => 0

def TAContinuous
    (A : TimedAutomaton Loc Clock Label EdgeId)
    (q : Loc) (v : ClockValuation Clock) (d : Time) : Prop :=
  0 ≤ d ∧ ∀ s, 0 ≤ s → s ≤ d → (A.invariant q).eval (advance v s)

def TAStep
    (A : TimedAutomaton Loc Clock Label EdgeId)
    (c : TimedConfig Loc Clock) (a : TimedAction Label)
    (c' : TimedConfig Loc Clock) : Prop :=
  ∃ e : EdgeId,
    TAContinuous A c.location c.valuation a.delay ∧
    (A.edge e).source = c.location ∧
    (A.edge e).label = a.label ∧
    (A.edge e).guard.eval (advance c.valuation a.delay) ∧
    c'.location = (A.edge e).target ∧
    c'.valuation = reset (A.edge e).resets (advance c.valuation a.delay) ∧
    (A.invariant c'.location).eval c'.valuation

inductive TARuns
    (A : TimedAutomaton Loc Clock Label EdgeId) :
    TimedConfig Loc Clock → TimedWord Label → TimedConfig Loc Clock → Prop
  | nil (c) : TARuns A c [] c
  | cons {c c₁ c₂ a w} :
      TAStep A c a c₁ → TARuns A c₁ w c₂ → TARuns A c (a :: w) c₂

def TAAccepts
    (A : TimedAutomaton Loc Clock Label EdgeId) (w : TimedWord Label) : Prop :=
  ∃ c,
    TARuns A ⟨A.initial, zeroValuation⟩ w c ∧ A.accepting c.location

/-! ## Stopwatch automata -/

structure StopwatchAutomaton (Loc Clock Label EdgeId : Type) where
  initial : Loc
  accepting : Loc → Prop
  invariant : Loc → ClockConstraint Clock
  rate : Loc → Clock → Bool
  edge : EdgeId → TimedEdge Loc Clock Label

def SWAContinuous
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (q : Loc) (v : ClockValuation Clock) (d : Time) : Prop :=
  0 ≤ d ∧ ∀ s, 0 ≤ s → s ≤ d →
    (A.invariant q).eval (advanceAtRate (A.rate q) v s)

def SWAStep
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (c : TimedConfig Loc Clock) (a : TimedAction Label)
    (c' : TimedConfig Loc Clock) : Prop :=
  ∃ e : EdgeId,
    SWAContinuous A c.location c.valuation a.delay ∧
    (A.edge e).source = c.location ∧
    (A.edge e).label = a.label ∧
    (A.edge e).guard.eval
      (advanceAtRate (A.rate c.location) c.valuation a.delay) ∧
    c'.location = (A.edge e).target ∧
    c'.valuation = reset (A.edge e).resets
      (advanceAtRate (A.rate c.location) c.valuation a.delay) ∧
    (A.invariant c'.location).eval c'.valuation

inductive SWARuns
    (A : StopwatchAutomaton Loc Clock Label EdgeId) :
    TimedConfig Loc Clock → TimedWord Label → TimedConfig Loc Clock → Prop
  | nil (c) : SWARuns A c [] c
  | cons {c c₁ c₂ a w} :
      SWAStep A c a c₁ → SWARuns A c₁ w c₂ → SWARuns A c (a :: w) c₂

def SWAAccepts
    (A : StopwatchAutomaton Loc Clock Label EdgeId) (w : TimedWord Label) : Prop :=
  ∃ c,
    SWARuns A ⟨A.initial, zeroValuation⟩ w c ∧ A.accepting c.location

/-- A timed automaton is the stopwatch automaton in which every rate is one. -/
def TimedAutomaton.toStopwatch
    (A : TimedAutomaton Loc Clock Label EdgeId) :
    StopwatchAutomaton Loc Clock Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  invariant := A.invariant
  rate := fun _ _ => true
  edge := A.edge

theorem advanceAtRate_true (v : ClockValuation Clock) (d : Time) :
    advanceAtRate (fun _ => true) v d = advance v d := by
  funext x
  simp [advanceAtRate, advance]

theorem taContinuous_toStopwatch
    (A : TimedAutomaton Loc Clock Label EdgeId) :
    SWAContinuous A.toStopwatch q v d ↔ TAContinuous A q v d := by
  simp [SWAContinuous, TAContinuous, TimedAutomaton.toStopwatch,
    advanceAtRate_true]

theorem taStep_toStopwatch
    (A : TimedAutomaton Loc Clock Label EdgeId) :
    SWAStep A.toStopwatch c a c' ↔ TAStep A c a c' := by
  simp [SWAStep, TAStep, SWAContinuous, TAContinuous,
    TimedAutomaton.toStopwatch, advanceAtRate_true]

theorem taRuns_toStopwatch
    (A : TimedAutomaton Loc Clock Label EdgeId) :
    ∀ {c w c'}, SWARuns A.toStopwatch c w c' ↔ TARuns A c w c' := by
  intro c w c'
  constructor
  · intro h
    induction h with
    | nil c => exact TARuns.nil c
    | cons hstep hrun ih =>
        exact TARuns.cons ((taStep_toStopwatch A).mp hstep) ih
  · intro h
    induction h with
    | nil c => exact SWARuns.nil c
    | cons hstep hrun ih =>
        exact SWARuns.cons ((taStep_toStopwatch A).mpr hstep) ih

theorem taAccepts_toStopwatch
    (A : TimedAutomaton Loc Clock Label EdgeId) (w : TimedWord Label) :
    SWAAccepts A.toStopwatch w ↔ TAAccepts A w := by
  constructor
  · rintro ⟨c, hrun, hacc⟩
    exact ⟨c, (taRuns_toStopwatch A).mp hrun, hacc⟩
  · rintro ⟨c, hrun, hacc⟩
    exact ⟨c, (taRuns_toStopwatch A).mpr hrun, hacc⟩


end
end LHA.Automata
