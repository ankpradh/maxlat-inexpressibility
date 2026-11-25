module

public import LHA.General.BooleanInvariants

/-!
# Cassez--Larsen syntax with unrestricted linear invariants

Expressions have integer coefficients, comparisons have natural-number
constants, assignments are integer affine maps, and rate intervals have
integer endpoints. Guards and invariants are arbitrary finite Boolean
combinations of comparisons, so they need not be convex.

`CLAutomaton.toReal` casts the integer data of a `CLAutomaton` to real
numbers, and the automaton is interpreted as the resulting `LinearHybridAutomaton`.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

structure CLExpression (Var : Type) where
  coefficient : Var → ℤ

def CLExpression.eval [Fintype Var]
    (e : CLExpression Var) (v : LHValuation Var) : ℝ :=
  ∑ x, (e.coefficient x : ℝ) * v x

def CLExpression.toReal (e : CLExpression Var) : LinearExpression Var :=
  ⟨fun x => (e.coefficient x : ℝ)⟩

@[simp] theorem CLExpression.eval_toReal [Fintype Var]
    (e : CLExpression Var) (v : LHValuation Var) :
    e.toReal.eval v = e.eval v := rfl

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

def CLConstraint.eval [Fintype Var] (v : LHValuation Var) :
    CLConstraint Var → Prop
  | .truth => True
  | .lt e c => e.eval v < (c : ℝ)
  | .eq e c => e.eval v = (c : ℝ)
  | .gt e c => (c : ℝ) < e.eval v
  | .not p => ¬ p.eval v
  | .and p q => p.eval v ∧ q.eval v
  | .or p q => p.eval v ∨ q.eval v

@[simp] theorem CLConstraint.eval_toReal [Fintype Var]
    (p : CLConstraint Var) (v : LHValuation Var) :
    p.toReal.eval v ↔ p.eval v := by
  induction p <;> simp_all [CLConstraint.toReal, CLConstraint.eval,
    LinearConstraint.eval]

structure CLAssignment (Var : Type) where
  matrix : Var → Var → ℤ
  offset : Var → ℤ

def CLAssignment.apply [Fintype Var]
    (a : CLAssignment Var) (v : LHValuation Var) : LHValuation Var :=
  fun x => (∑ y, (a.matrix x y : ℝ) * v y) + (a.offset x : ℝ)

def CLAssignment.toReal (a : CLAssignment Var) : LinearAssignment Var where
  matrix := fun x y => (a.matrix x y : ℝ)
  offset := fun x => (a.offset x : ℝ)

@[simp] theorem CLAssignment.apply_toReal [Fintype Var]
    (a : CLAssignment Var) (v : LHValuation Var) :
    a.toReal.apply v = a.apply v := rfl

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

theorem CLConstraint.finite_convex_decomposition [Fintype Var]
    (p : CLConstraint Var) :
    ∃ qs : List (LinearConstraint Var),
      (∀ q ∈ qs, PolyhedralConstraint q) ∧
      (∀ v, p.eval v ↔ ∃ q ∈ qs, q.eval v) := by
  obtain ⟨qs, hpoly, heval⟩ :=
    unrestricted_invariant_finite_convex_decomposition p.toReal
  refine ⟨qs, hpoly, ?_⟩
  intro v
  exact (p.eval_toReal v).symm.trans (heval v)

theorem CLAutomaton.segment_encoding_exact
    [Fintype Loc] [Fintype Var] [Fintype Label] [Fintype EdgeId]
    (A : CLAutomaton Loc Var Label EdgeId)
    (q : Loc) (v : LHValuation Var) (d : ℝ) (z : LHValuation Var) :
    ChangeFeasible A.toReal q v d z ↔
      ∃ slope : LHValuation Var,
        LHAContinuous A.toReal q v d slope ∧
          (∀ x, z x = slope x * d) :=
  changeFeasible_iff_exists_segment A.toReal q v d z

end

end LHA.General
