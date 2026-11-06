import LHA.Automata
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear hybrid automata with unobservable time

This is a conservative real-coefficient extension of the linear hybrid
automata used by Cassez and Larsen.  Their integer-coefficient constraints,
assignments, and derivative bounds form a subclass.  Proving the separation
for the real-coefficient model therefore also proves it for the original
model.  Locations and edges may be unobservable, and time spent in an
unobservable location is omitted from the timed word.
-/

namespace LHA.Core

open Common.Queue
open LHA.Automata

noncomputable section

abbrev LHValuation (Var : Type) := Var → ℝ

structure LinearExpression (Var : Type) where
  coefficient : Var → ℝ

def LinearExpression.eval [Fintype Var]
    (e : LinearExpression Var) (v : LHValuation Var) : ℝ :=
  Finset.univ.sum fun x => e.coefficient x * v x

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

structure LinearAssignment (Var : Type) where
  matrix : Var → Var → ℝ
  offset : Var → ℝ

def LinearAssignment.apply [Fintype Var]
    (a : LinearAssignment Var) (v : LHValuation Var) : LHValuation Var :=
  fun x => (Finset.univ.sum fun y => a.matrix x y * v y) + a.offset x

structure LHAEdge (Loc Var Label : Type) where
  source : Loc
  guard : LinearConstraint Var
  label : Option Label
  assignment : LinearAssignment Var
  target : Loc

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

def LHAContinuous [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (v : LHValuation Var) (d : ℝ)
    (slope : LHValuation Var) : Prop :=
  0 ≤ d ∧ AdmissibleSlope A q slope ∧
    ∀ u, 0 ≤ u → u ≤ d →
      (A.invariant q).eval (advanceAtSlope v slope u)

structure LHASegment (Var EdgeId : Type) where
  duration : ℝ
  nonnegative : 0 ≤ duration
  slope : LHValuation Var
  edge : EdgeId

def LHASegmentStep [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : LHAConfig Loc Var) (s : LHASegment Var EdgeId)
    (c' : LHAConfig Loc Var) : Prop :=
  LHAContinuous A c.location c.valuation s.duration s.slope ∧
    (A.edge s.edge).source = c.location ∧
    (A.edge s.edge).guard.eval
      (advanceAtSlope c.valuation s.slope s.duration) ∧
    c'.location = (A.edge s.edge).target ∧
    c'.valuation = (A.edge s.edge).assignment.apply
      (advanceAtSlope c.valuation s.slope s.duration) ∧
    (A.invariant c'.location).eval c'.valuation

inductive LHARuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHAConfig Loc Var → List (LHASegment Var EdgeId) →
      LHAConfig Loc Var → Prop
  | nil (c) : LHARuns A c [] c
  | cons {c c₁ c₂ s run} :
      LHASegmentStep A c s c₁ → LHARuns A c₁ run c₂ →
        LHARuns A c (s :: run) c₂

def segmentObservedDuration [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (s : LHASegment Var EdgeId) : ℝ :=
  if A.observable (A.edge s.edge).source then s.duration else 0

theorem segmentObservedDuration_nonnegative [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (s : LHASegment Var EdgeId) :
    0 ≤ segmentObservedDuration A s := by
  simp only [segmentObservedDuration]
  split <;> simp [s.nonnegative]

/-- Remove silent edges and time spent in unobservable locations.  Observable
time preceding silent edges is accumulated into the delay of the next visible
edge. -/
def projectSegmentsFrom [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    (pending : ℝ) → 0 ≤ pending → List (LHASegment Var EdgeId) →
      TimedWord Label
  | _, _, [] => []
  | pending, hpending, s :: run =>
      let elapsed := pending + segmentObservedDuration A s
      have helapsed : 0 ≤ elapsed :=
        add_nonneg hpending (segmentObservedDuration_nonnegative A s)
      match (A.edge s.edge).label with
      | none => projectSegmentsFrom A elapsed helapsed run
      | some a => ⟨elapsed, helapsed, a⟩ ::
          projectSegmentsFrom A 0 le_rfl run

def projectSegments [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (run : List (LHASegment Var EdgeId)) : TimedWord Label :=
  projectSegmentsFrom A 0 le_rfl run

structure AbsoluteTimedAction (Label : Type) where
  time : ℝ
  label : Label

abbrev AbsoluteTimedWord (Label : Type) := List (AbsoluteTimedAction Label)

def observedEnd [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    ℝ → List (LHASegment Var EdgeId) → ℝ
  | t, [] => t
  | t, s :: run => observedEnd A (t + segmentObservedDuration A s) run

def projectAbsoluteFrom [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    ℝ → List (LHASegment Var EdgeId) → AbsoluteTimedWord Label
  | _, [] => []
  | t, s :: run =>
      let t' := t + segmentObservedDuration A s
      match (A.edge s.edge).label with
      | none => projectAbsoluteFrom A t' run
      | some a => ⟨t', a⟩ :: projectAbsoluteFrom A t' run

def projectAbsolute [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (run : List (LHASegment Var EdgeId)) : AbsoluteTimedWord Label :=
  projectAbsoluteFrom A 0 run

theorem observedEnd_append [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (t : ℝ) (u v : List (LHASegment Var EdgeId)) :
    observedEnd A t (u ++ v) = observedEnd A (observedEnd A t u) v := by
  induction u generalizing t with
  | nil => rfl
  | cons s u ih =>
      simp only [List.cons_append, observedEnd]
      exact ih _

theorem projectAbsoluteFrom_append [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (t : ℝ) (u v : List (LHASegment Var EdgeId)) :
    projectAbsoluteFrom A t (u ++ v) =
      projectAbsoluteFrom A t u ++
        projectAbsoluteFrom A (observedEnd A t u) v := by
  induction u generalizing t with
  | nil => rfl
  | cons s u ih =>
      simp only [List.cons_append, projectAbsoluteFrom, observedEnd]
      split
      · exact ih _
      · simp only [List.cons_append, List.cons.injEq, true_and]
        exact ih _

theorem lhaRuns_append [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHARuns A c (u ++ v) c' ↔
      ∃ cMid, LHARuns A c u cMid ∧ LHARuns A cMid v c' := by
  induction u generalizing c with
  | nil =>
      constructor
      · intro h
        exact ⟨c, LHARuns.nil c, h⟩
      · rintro ⟨cMid, hnil, hrun⟩
        cases hnil
        exact hrun
  | cons s u ih =>
      constructor
      · intro h
        cases h with
        | cons hstep hrun =>
            obtain ⟨cMid, hu, hv⟩ := ih.mp hrun
            exact ⟨cMid, LHARuns.cons hstep hu, hv⟩
      · rintro ⟨cMid, hprefix, hsuffix⟩
        cases hprefix with
        | cons hstep hrun =>
            exact LHARuns.cons hstep (ih.mpr ⟨cMid, hrun, hsuffix⟩)

/-- Run semantics indexed directly by the visible absolute-time word.  Silent
edges change the configuration and the observed clock without consuming an
event. -/
inductive LHAObservedRuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHAConfig Loc Var → ℝ → AbsoluteTimedWord Label →
      LHAConfig Loc Var → ℝ → Prop
  | nil (c) (t) : LHAObservedRuns A c t [] c t
  | silent {c c₁ c₂ t t' w} (s : LHASegment Var EdgeId) :
      LHASegmentStep A c s c₁ → (A.edge s.edge).label = none →
      LHAObservedRuns A c₁ (t + segmentObservedDuration A s) w c₂ t' →
      LHAObservedRuns A c t w c₂ t'
  | visible {c c₁ c₂ t t' w a} (s : LHASegment Var EdgeId) :
      LHASegmentStep A c s c₁ → (A.edge s.edge).label = some a →
      LHAObservedRuns A c₁ (t + segmentObservedDuration A s) w c₂ t' →
      LHAObservedRuns A c t
        (⟨t + segmentObservedDuration A s, a⟩ :: w) c₂ t'

theorem observedRuns_trans [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hu : LHAObservedRuns A c t u cMid tMid)
    (hv : LHAObservedRuns A cMid tMid v c' t') :
    LHAObservedRuns A c t (u ++ v) c' t' := by
  induction hu with
  | nil => exact hv
  | silent s hstep hlabel hrun ih =>
      exact LHAObservedRuns.silent s hstep hlabel (ih hv)
  | visible s hstep hlabel hrun ih =>
      exact LHAObservedRuns.visible s hstep hlabel (ih hv)

private theorem observedRuns_split_eq [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (h : LHAObservedRuns A c t w c' t')
    (hw : w = u ++ v) :
    ∃ cMid tMid,
      LHAObservedRuns A c t u cMid tMid ∧
        LHAObservedRuns A cMid tMid v c' t' := by
  induction h generalizing u v with
  | nil c t =>
      cases u with
      | nil =>
          simp only [List.nil_append] at hw
          subst v
          exact ⟨c, t, LHAObservedRuns.nil c t, LHAObservedRuns.nil c t⟩
      | cons a u => simp at hw
  | silent s hstep hlabel hrun ih =>
      obtain ⟨cMid, tMid, hu, hv⟩ := ih hw
      exact ⟨cMid, tMid, LHAObservedRuns.silent s hstep hlabel hu, hv⟩
  | visible s hstep hlabel hrun ih =>
      cases u with
      | nil =>
          have hvword := hw
          simp only [List.nil_append] at hvword
          subst v
          exact ⟨_, _, LHAObservedRuns.nil _ _,
            LHAObservedRuns.visible s hstep hlabel hrun⟩
      | cons b u =>
          simp only [List.cons_append, List.cons.injEq] at hw
          obtain ⟨hhead, htail⟩ := hw
          cases hhead
          obtain ⟨cMid, tMid, hu, hv⟩ := ih htail
          exact ⟨cMid, tMid,
            LHAObservedRuns.visible s hstep hlabel hu, hv⟩

theorem observedRuns_append [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHAObservedRuns A c t (u ++ v) c' t' ↔
      ∃ cMid tMid,
        LHAObservedRuns A c t u cMid tMid ∧
          LHAObservedRuns A cMid tMid v c' t' := by
  constructor
  · intro h
    exact observedRuns_split_eq A h rfl
  · rintro ⟨cMid, tMid, hu, hv⟩
    exact observedRuns_trans A hu hv

def LHAAccepts [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (w : TimedWord Label) : Prop :=
  ∃ run final,
    LHARuns A ⟨A.initial, lhaZeroValuation⟩ run final ∧
      projectSegments A run = w ∧ A.accepting final.location

def LHAAcceptsAbsolute [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ run final,
    LHARuns A ⟨A.initial, lhaZeroValuation⟩ run final ∧
      projectAbsolute A run = w ∧ A.accepting final.location

def LHAAcceptsObserved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ final tFinal,
    LHAObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0 w final tFinal ∧
      A.accepting final.location

end

end LHA.Core
