import Mathlib.Data.Real.Basic

/-!
# Dense-time semantics for MTL and TPTL

This file formalizes the interval-based (continuous-time) semantics used in
Bouyer--Chevalier--Markey, *On the expressiveness of TPTL and MTL*.

Time is the subtype of nonnegative real numbers.  A trace is presented
extensionally as its labeling function.  The countermodels will additionally
be proved to be locally finite impulse traces, hence to induce timed state
sequences of the kind used in the paper.
-/

namespace Temporal

/-- Nonnegative dense time. -/
abbrev Time := {t : ℝ // 0 ≤ t}

namespace Time

instance : Zero Time := ⟨⟨0, le_rfl⟩⟩

@[simp]
theorem coe_zero : ((0 : Time) : ℝ) = 0 := rfl

/-- The elapsed real time from `s` to `t`. -/
def elapsed (s t : Time) : ℝ := (t : ℝ) - (s : ℝ)

end Time

/-- An extensional presentation of a continuously observed timed state sequence. -/
abbrev Trace (AP : Type*) := Time → Set AP

/-- Rational-bound intervals used to decorate MTL modalities. `none` is `+∞`. -/
structure RatInterval where
  lower : ℚ
  upper : Option ℚ
  lowerClosed : Bool
  upperClosed : Bool
  deriving DecidableEq, Repr

namespace RatInterval

/-- Membership after embedding rational bounds into the real time domain. -/
def Mem (I : RatInterval) (d : ℝ) : Prop :=
  (if I.lowerClosed then (I.lower : ℝ) ≤ d else (I.lower : ℝ) < d) ∧
    match I.upper with
    | none => True
    | some u => if I.upperClosed then d ≤ (u : ℝ) else d < (u : ℝ)

/-- The unconstrained strict-future interval `(0,∞)`. -/
def univ : RatInterval := ⟨0, none, false, false⟩

/-- The interval `(0,q)`. -/
def lt (q : ℚ) : RatInterval := ⟨0, some q, false, false⟩

/-- The interval `(0,q]`. -/
def le (q : ℚ) : RatInterval := ⟨0, some q, false, true⟩

/-- The singleton interval `{q}`. -/
def eq (q : ℚ) : RatInterval := ⟨q, some q, true, true⟩

/-- The interval `(q,∞)`. -/
def gt (q : ℚ) : RatInterval := ⟨q, none, false, false⟩

/-- The interval `[q,∞)`. -/
def ge (q : ℚ) : RatInterval := ⟨q, none, true, false⟩

@[simp] theorem mem_univ {d : ℝ} : Mem univ d ↔ 0 < d := by
  simp [Mem, univ]

@[simp] theorem mem_lt {q : ℚ} {d : ℝ} : Mem (lt q) d ↔ 0 < d ∧ d < (q : ℝ) := by
  simp [Mem, lt]

@[simp] theorem mem_le {q : ℚ} {d : ℝ} : Mem (le q) d ↔ 0 < d ∧ d ≤ (q : ℝ) := by
  simp [Mem, le]

@[simp] theorem mem_eq {q : ℚ} {d : ℝ} : Mem (eq q) d ↔ d = (q : ℝ) := by
  simp only [Mem, eq, if_true, Option.some.injEq]
  constructor
  · exact fun h => le_antisymm h.2 h.1
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

@[simp] theorem mem_gt {q : ℚ} {d : ℝ} : Mem (gt q) d ↔ (q : ℝ) < d := by
  simp [Mem, gt]

@[simp] theorem mem_ge {q : ℚ} {d : ℝ} : Mem (ge q) d ↔ (q : ℝ) ≤ d := by
  simp [Mem, ge]

end RatInterval

/-- Metric Temporal Logic with rational-bound intervals and strict until. -/
inductive MTL (AP : Type*) where
  | atom (p : AP)
  | and (φ ψ : MTL AP)
  | neg (φ : MTL AP)
  | until (φ : MTL AP) (I : RatInterval) (ψ : MTL AP)
  deriving Repr

namespace MTL

variable {AP : Type*}

/-- Interval-based satisfaction. The witness and all intermediate observations
range over every nonnegative real time, not merely event positions. -/
def Sat (κ : Trace AP) (t : Time) : MTL AP → Prop
  | .atom p => p ∈ κ t
  | .and φ ψ => Sat κ t φ ∧ Sat κ t ψ
  | .neg φ => ¬ Sat κ t φ
  | .until φ I ψ =>
      ∃ u : Time, t < u ∧ I.Mem (Time.elapsed t u) ∧ Sat κ u ψ ∧
        ∀ z : Time, t < z → z < u → Sat κ z φ

/-- Initial satisfaction at time zero. -/
def Holds (κ : Trace AP) (φ : MTL AP) : Prop := Sat κ 0 φ

/-- Temporal height (maximum nesting depth of until modalities). -/
def height : MTL AP → ℕ
  | .atom _ => 0
  | .and φ ψ => max φ.height ψ.height
  | .neg φ => φ.height
  | .until φ _ ψ => max φ.height ψ.height + 1

section Derived

variable [Inhabited AP]

def top : MTL AP := .neg (.and (.atom default) (.neg (.atom default)))
def or (φ ψ : MTL AP) : MTL AP := .neg (.and (.neg φ) (.neg ψ))
def imp (φ ψ : MTL AP) : MTL AP := or (.neg φ) ψ
def eventually (φ : MTL AP) : MTL AP := .until top RatInterval.univ φ
def eventuallyIn (I : RatInterval) (φ : MTL AP) : MTL AP := .until top I φ
def always (φ : MTL AP) : MTL AP := .neg (eventually (.neg φ))

@[simp] theorem sat_top (κ : Trace AP) (t : Time) : Sat κ t (top : MTL AP) := by
  simp [top, Sat]

@[simp] theorem sat_or (κ : Trace AP) (t : Time) (φ ψ : MTL AP) :
    Sat κ t (or φ ψ) ↔ Sat κ t φ ∨ Sat κ t ψ := by
  classical
  by_cases h : Sat κ t φ <;> simp [or, Sat, h]

@[simp] theorem sat_imp (κ : Trace AP) (t : Time) (φ ψ : MTL AP) :
    Sat κ t (imp φ ψ) ↔ (Sat κ t φ → Sat κ t ψ) := by
  classical
  by_cases h : Sat κ t φ <;> simp [imp, or, Sat, h]

end Derived

end MTL

/-- Comparisons appearing in TPTL clock constraints. -/
inductive ClockCmp where
  | le | lt | eq | gt | ge
  deriving DecidableEq, Repr

namespace ClockCmp

def Holds : ClockCmp → ℝ → ℚ → Prop
  | le, x, c => x ≤ (c : ℝ)
  | lt, x, c => x < (c : ℝ)
  | eq, x, c => x = (c : ℝ)
  | gt, x, c => x > (c : ℝ)
  | ge, x, c => x ≥ (c : ℝ)

end ClockCmp

/-- Timed Propositional Temporal Logic with explicit reset clocks. -/
inductive TPTL (AP Clock : Type*) where
  | atom (p : AP)
  | and (φ ψ : TPTL AP Clock)
  | neg (φ : TPTL AP Clock)
  | until (φ ψ : TPTL AP Clock)
  | clock (x : Clock) (op : ClockCmp) (c : ℚ)
  | reset (x : Clock) (φ : TPTL AP Clock)
  deriving Repr

namespace TPTL

variable {AP Clock : Type*} [DecidableEq Clock]

abbrev Valuation (Clock : Type*) := Clock → ℝ

/-- Interval-based TPTL satisfaction. A valuation records the absolute real
time of the most recent reset of each formula clock. -/
def Sat (κ : Trace AP) (t : Time) (v : Valuation Clock) : TPTL AP Clock → Prop
  | .atom p => p ∈ κ t
  | .and φ ψ => Sat κ t v φ ∧ Sat κ t v ψ
  | .neg φ => ¬ Sat κ t v φ
  | .until φ ψ =>
      ∃ u : Time, t < u ∧ Sat κ u v ψ ∧
        ∀ z : Time, t < z → z < u → Sat κ z v φ
  | .clock x op c => op.Holds ((t : ℝ) - v x) c
  | .reset x φ => Sat κ t (Function.update v x (t : ℝ)) φ

/-- Initial satisfaction at time zero with every clock initialized to zero. -/
def Holds (κ : Trace AP) (φ : TPTL AP Clock) : Prop := Sat κ 0 (fun _ => 0) φ

section Derived

variable [Inhabited AP]

def top : TPTL AP Clock := .neg (.and (.atom default) (.neg (.atom default)))
def or (φ ψ : TPTL AP Clock) : TPTL AP Clock := .neg (.and (.neg φ) (.neg ψ))
def imp (φ ψ : TPTL AP Clock) : TPTL AP Clock := or (.neg φ) ψ
def eventually (φ : TPTL AP Clock) : TPTL AP Clock := .until top φ
def always (φ : TPTL AP Clock) : TPTL AP Clock := .neg (eventually (.neg φ))

@[simp] theorem sat_top (κ : Trace AP) (t : Time) (v : Valuation Clock) :
    Sat κ t v (top : TPTL AP Clock) := by
  simp [top, Sat]

@[simp] theorem sat_or (κ : Trace AP) (t : Time) (v : Valuation Clock)
    (φ ψ : TPTL AP Clock) :
    Sat κ t v (or φ ψ) ↔ Sat κ t v φ ∨ Sat κ t v ψ := by
  classical
  by_cases h : Sat κ t v φ <;> simp [or, Sat, h]

@[simp] theorem sat_imp (κ : Trace AP) (t : Time) (v : Valuation Clock)
    (φ ψ : TPTL AP Clock) :
    Sat κ t v (imp φ ψ) ↔ (Sat κ t v φ → Sat κ t v ψ) := by
  classical
  by_cases h : Sat κ t v φ <;> simp [imp, or, Sat, h]

end Derived

end TPTL


end Temporal
