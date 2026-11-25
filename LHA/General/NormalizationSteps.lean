module

public import LHA.General.CLRuns

/-!
# Concrete entry and exit steps of the invariant-free construction

Stored values are unchanged during a flow piece, and the extra clock
measures its duration. This file checks the actual affine assignments and
guards of the transformed automaton, rather than assuming their intended
meaning.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

def workValuation (saved current : LHValuation (Fin d)) (duration : ℝ) :
    LHValuation (WorkVar d) := fun i => match i with
  | none => duration
  | some (false, x) => saved x
  | some (true, x) => current x

def boundaryValuation (v : LHValuation (Fin d)) : LHValuation (WorkVar d) :=
  workValuation 0 v 0

def boundaryConfig (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (q : Loc) (v : LHValuation (Fin d)) : LHAConfig (WorkLoc A) (WorkVar d) :=
  ⟨.inl q, boundaryValuation v⟩

def flowConfig (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) (saved current : LHValuation (Fin d)) (duration : ℝ) :
    LHAConfig (WorkLoc A) (WorkVar d) :=
  ⟨.inr piece, workValuation saved current duration⟩

def workSlope (slope : LHValuation (Fin d)) : LHValuation (WorkVar d) :=
  workValuation 0 slope 1

@[simp] theorem current_workValuation (v v' : LHValuation (Fin d)) (duration : ℝ) :
    currentValuation (workValuation v v' duration) = v' := rfl

@[simp] theorem saved_workValuation (v v' : LHValuation (Fin d)) (duration : ℝ) :
    savedValuation (workValuation v v' duration) = v := rfl

theorem enterAssignment_apply (w : LHValuation (WorkVar d)) :
    (enterAssignment : LinearAssignment (WorkVar d)).apply w =
      workValuation (currentValuation w) (currentValuation w) 0 := by
  classical
  funext i
  cases i with
  | none => simp [enterAssignment, LinearAssignment.apply, workValuation]
  | some bx =>
      rcases bx with ⟨b, x⟩
      cases b <;> simp [enterAssignment, LinearAssignment.apply,
        workValuation, currentValuation]

theorem clearAssignment_apply (w : LHValuation (WorkVar d)) :
    (clearAssignment : LinearAssignment (WorkVar d)).apply w =
      boundaryValuation (currentValuation w) := by
  classical
  funext i
  cases i with
  | none => simp [clearAssignment, LinearAssignment.apply,
      boundaryValuation, workValuation]
  | some bx =>
      rcases bx with ⟨b, x⟩
      cases b <;> simp [clearAssignment, LinearAssignment.apply,
        boundaryValuation, workValuation, currentValuation]

theorem originalAssignment_apply (a : LinearAssignment (Fin d))
    (w : LHValuation (WorkVar d)) :
    (originalAssignment a).apply w =
      boundaryValuation (a.apply (currentValuation w)) := by
  funext i
  cases i with
  | none => simp [originalAssignment, LinearAssignment.apply,
      boundaryValuation, workValuation]
  | some bx =>
      rcases bx with ⟨b, x⟩
      cases b <;> simp [originalAssignment, LinearAssignment.apply,
        boundaryValuation, workValuation, currentValuation,
        Fintype.sum_option, Fintype.sum_prod_type]

theorem advance_workValuation (v : LHValuation (Fin d))
    (slope : LHValuation (Fin d)) (duration : ℝ) :
    advanceAtSlope (workValuation v v 0) (workSlope slope) duration =
      workValuation v (advanceAtSlope v slope duration) duration := by
  funext i
  cases i with
  | none => simp [advanceAtSlope, workValuation, workSlope]
  | some bx =>
      rcases bx with ⟨b, x⟩
      cases b <;> simp [advanceAtSlope, workValuation, workSlope]

theorem workSlope_admissible
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (piece : PieceIndex A)
    (slope : LHValuation (Fin d)) (hr : AdmissibleSlope A piece.1 slope) :
    AdmissibleSlope (normalizedLHA A) (.inr piece) (workSlope slope) := by
  intro i
  cases i with
  | none => simp [normalizedLHA, workRate, workSlope, workValuation]
  | some bx =>
      rcases bx with ⟨b, x⟩
      cases b
      · simp [normalizedLHA, workRate, workSlope, workValuation]
      · exact hr x

def entrySegment (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) : LHASegment (WorkVar d) (WorkEdge A) :=
  ⟨0, le_rfl, 0, .inr (false, piece)⟩

def exitSegment (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (piece : PieceIndex A) (duration : ℝ) (hd : 0 ≤ duration)
    (slope : LHValuation (Fin d)) : LHASegment (WorkVar d) (WorkEdge A) :=
  ⟨duration, hd, workSlope slope, .inr (true, piece)⟩

theorem entrySegment_step
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (piece : PieceIndex A)
    (v : LHValuation (Fin d)) (hi : (A.invariant piece.1).eval v) :
    LHASegmentStep (normalizedLHA A) (boundaryConfig A piece.1 v)
      (entrySegment A piece) (flowConfig A piece v v 0) := by
  have hadv : advanceAtSlope (boundaryValuation v) 0 0 = boundaryValuation v := by
    funext i
    simp [advanceAtSlope]
  refine ⟨⟨le_rfl, ?_, ?_⟩, rfl, ?_, rfl, ?_, trivial⟩
  · intro i
    simp [normalizedLHA, boundaryConfig, workRate, entrySegment]
  · intro u _ _
    trivial
  · change (mapConstraint currentExpression (A.invariant piece.1)).eval
      (advanceAtSlope (boundaryValuation v) 0 0)
    rw [hadv, currentGuard_eval]
    exact hi
  · change workValuation v v 0 = enterAssignment.apply
      (advanceAtSlope (boundaryValuation v) 0 0)
    rw [hadv, enterAssignment_apply]
    rfl

theorem exitSegment_step
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (piece : PieceIndex A)
    (v : LHValuation (Fin d)) (duration : ℝ) (hd : 0 ≤ duration)
    (slope : LHValuation (Fin d)) (hr : AdmissibleSlope A piece.1 slope)
    (hg : (exitGuard A piece).eval
      (workValuation v (advanceAtSlope v slope duration) duration)) :
    LHASegmentStep (normalizedLHA A) (flowConfig A piece v v 0)
      (exitSegment A piece duration hd slope)
      (boundaryConfig A piece.1 (advanceAtSlope v slope duration)) := by
  refine ⟨⟨hd, workSlope_admissible A piece slope hr, ?_⟩,
    rfl, ?_, rfl, ?_, trivial⟩
  · intro u _ _
    trivial
  · change (exitGuard A piece).eval
      (advanceAtSlope (workValuation v v 0) (workSlope slope) duration)
    rwa [advance_workValuation]
  · change boundaryValuation (advanceAtSlope v slope duration) =
      clearAssignment.apply
        (advanceAtSlope (workValuation v v 0) (workSlope slope) duration)
    rw [advance_workValuation, clearAssignment_apply]
    rfl

theorem normalized_single_piece_run
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (piece : PieceIndex A)
    (v : LHValuation (Fin d)) (duration : ℝ) (hd : 0 ≤ duration)
    (slope : LHValuation (Fin d)) (hr : AdmissibleSlope A piece.1 slope)
    (hi : (A.invariant piece.1).eval v)
    (hg : (exitGuard A piece).eval
      (workValuation v (advanceAtSlope v slope duration) duration)) (t : ℝ) :
    LHAObservedRuns (normalizedLHA A) (boundaryConfig A piece.1 v) t []
      (boundaryConfig A piece.1 (advanceAtSlope v slope duration))
      (t + observedDelay A piece.1 duration) := by
  have he := entrySegment_step A piece v hi
  have hx := exitSegment_step A piece v duration hd slope hr hg
  have hent : segmentObservedDuration (normalizedLHA A) (entrySegment A piece) = 0 := rfl
  have hext : segmentObservedDuration (normalizedLHA A)
      (exitSegment A piece duration hd slope) = observedDelay A piece.1 duration := rfl
  apply LHAObservedRuns.silent (entrySegment A piece) he rfl
  rw [hent, add_zero]
  apply LHAObservedRuns.silent (exitSegment A piece duration hd slope) hx rfl
  rw [hext]
  exact LHAObservedRuns.nil _ _

end

end LHA.General
