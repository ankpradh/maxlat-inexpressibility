module

public import LHA.General.CLModel
public import LHA.General.SegmentSubdivision

/-!
# An invariant-free automaton for unrestricted linear invariants

Boundary locations permit the original discrete transitions. A continuous
piece is performed in a separate location. On entry, the current valuation
is copied to frozen variables and a duration clock is reset. On exit, an
affine guard checks the original invariant at both endpoints and a convex
disjunct on the open interior. Zero-duration pieces use the endpoint checks.

This file defines the construction. Its timed-language equivalence is a
separate proof obligation and is not assumed here.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

abbrev WorkVar (d : ℕ) := Option (Bool × Fin d)

def currentValuation (w : LHValuation (WorkVar d)) : LHValuation (Fin d) :=
  fun x => w (some (true, x))

def savedValuation (w : LHValuation (WorkVar d)) : LHValuation (Fin d) :=
  fun x => w (some (false, x))

def currentExpression (e : LinearExpression (Fin d)) : LinearExpression (WorkVar d) where
  coefficient := fun i => match i with
    | some (true, x) => e.coefficient x
    | _ => 0

def savedExpression (e : LinearExpression (Fin d)) : LinearExpression (WorkVar d) where
  coefficient := fun i => match i with
    | some (false, x) => e.coefficient x
    | _ => 0

def endpointExpression (e : LinearExpression (Bool × Fin d)) :
    LinearExpression (WorkVar d) where
  coefficient := fun i => match i with
    | some bx => e.coefficient bx
    | none => 0

def durationExpression : LinearExpression (WorkVar d) where
  coefficient := fun i => match i with
    | none => 1
    | some _ => 0

def mapConstraint (lift : LinearExpression Var → LinearExpression Var') :
    LinearConstraint Var → LinearConstraint Var'
  | .truth => .truth
  | .lt e c => .lt (lift e) c
  | .eq e c => .eq (lift e) c
  | .gt e c => .gt (lift e) c
  | .not p => .not (mapConstraint lift p)
  | .and p q => .and (mapConstraint lift p) (mapConstraint lift q)
  | .or p q => .or (mapConstraint lift p) (mapConstraint lift q)

def enterAssignment : LinearAssignment (WorkVar d) := by
  classical
  exact
    { matrix := fun i j => match i with
        | none => 0
        | some (_, x) => if j = some (true, x) then 1 else 0
      offset := fun _ => 0 }

def clearAssignment : LinearAssignment (WorkVar d) := by
  classical
  exact
    { matrix := fun i j => match i with
        | some (true, x) => if j = some (true, x) then 1 else 0
        | _ => 0
      offset := fun _ => 0 }

def originalAssignment (a : LinearAssignment (Fin d)) : LinearAssignment (WorkVar d) where
  matrix := fun i j => match i, j with
    | some (true, x), some (true, y) => a.matrix x y
    | _, _ => 0
  offset := fun i => match i with
    | some (true, x) => a.offset x
    | _ => 0

abbrev PieceIndex
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) :=
  (q : Loc) × Fin (linearDNF true (A.invariant q)).length

abbrev WorkLoc (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) :=
  Loc ⊕ PieceIndex A

abbrev WorkEdge (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) :=
  EdgeId ⊕ (Bool × PieceIndex A)

def pieceConstraint (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) : LinearConstraint (Fin d) :=
  (linearDNF true (A.invariant piece.1)).get piece.2

theorem pieceConstraint_mem (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) :
    pieceConstraint A piece ∈ linearDNF true (A.invariant piece.1) :=
  List.get_mem _ _

theorem pieceConstraint_polyhedral (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) : PolyhedralConstraint (pieceConstraint A piece) :=
  linearDNF_polyhedral (A.invariant piece.1) true _ (pieceConstraint_mem A piece)

def exitGuard (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) : LinearConstraint (WorkVar d) :=
  .and (mapConstraint currentExpression (A.invariant piece.1))
    (.and (mapConstraint savedExpression (A.invariant piece.1))
      (.or (.eq durationExpression 0)
        (mapConstraint endpointExpression (openEndpointGuard (pieceConstraint A piece)))))

def workRate (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (rate : Loc → Fin d → ℝ)
    (q : WorkLoc A) (i : WorkVar d) : ℝ :=
  match q, i with
  | .inr _, none => 1
  | .inr piece, some (true, x) => rate piece.1 x
  | _, _ => 0

def workEdge (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (e : WorkEdge A) : LHAEdge (WorkLoc A) (WorkVar d) Label :=
  match e with
  | .inl e =>
      { source := .inl (A.edge e).source
        guard := mapConstraint currentExpression
          (.and (A.edge e).guard
            ((A.invariant (A.edge e).target).precomposeAssignment (A.edge e).assignment))
        label := (A.edge e).label
        assignment := originalAssignment (A.edge e).assignment
        target := .inl (A.edge e).target }
  | .inr (false, piece) =>
      { source := .inl piece.1
        guard := mapConstraint currentExpression (A.invariant piece.1)
        label := none
        assignment := enterAssignment
        target := .inr piece }
  | .inr (true, piece) =>
      { source := .inr piece
        guard := exitGuard A piece
        label := none
        assignment := clearAssignment
        target := .inl piece.1 }

def normalizedLHA (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) :
    LinearHybridAutomaton (WorkLoc A) (WorkVar d) Label (WorkEdge A) where
  initial := .inl A.initial
  accepting := fun q => match q with
    | .inl q => A.accepting q
    | .inr _ => False
  observable := fun q => match q with
    | .inl _ => false
    | .inr piece => A.observable piece.1
  invariant := fun _ => .truth
  lowerRate := workRate A A.lowerRate
  upperRate := workRate A A.upperRate
  rateBounds := by
    intro q i
    cases q with
    | inl q => simp [workRate]
    | inr piece =>
      cases i with
      | none => simp [workRate]
      | some bx =>
        rcases bx with ⟨b, x⟩
        cases b
        · simp [workRate]
        · simpa [workRate] using A.rateBounds piece.1 x
  edge := workEdge A

theorem normalizedLHA_invariant_free
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) :
    InvariantFree (normalizedLHA A) := fun _ => rfl

theorem normalizedLHA_variable_count (d : ℕ) :
    Fintype.card (WorkVar d) = 2 * d + 1 := by
  simp [WorkVar, Fintype.card_option, Fintype.card_prod]

end

end LHA.General
