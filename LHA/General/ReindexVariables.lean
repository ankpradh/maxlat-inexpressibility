module

public import LHA.General.LanguageEquivalence
public import LHA.Core.LHATimeScaling

@[expose] public section

namespace LHA.General
open LHA.Core
noncomputable section

def reindexValuation (e : Var ≃ Var') (v : LHValuation Var) : LHValuation Var' :=
  fun x => v (e.symm x)

def reindexExpression (e : Var ≃ Var') (p : LinearExpression Var) :
    LinearExpression Var' := ⟨fun x => p.coefficient (e.symm x)⟩

theorem reindexExpression_eval [Fintype Var] [Fintype Var']
    (e : Var ≃ Var') (p : LinearExpression Var) (v : LHValuation Var) :
    (reindexExpression e p).eval (reindexValuation e v) = p.eval v := by
  exact e.symm.sum_comp (fun x => p.coefficient x * v x)

def reindexAssignment (e : Var ≃ Var') (a : LinearAssignment Var) :
    LinearAssignment Var' where
  matrix := fun x y => a.matrix (e.symm x) (e.symm y)
  offset := fun x => a.offset (e.symm x)

theorem reindexAssignment_apply [Fintype Var] [Fintype Var']
    (e : Var ≃ Var') (a : LinearAssignment Var) (v : LHValuation Var) :
    (reindexAssignment e a).apply (reindexValuation e v) =
      reindexValuation e (a.apply v) := by
  funext x
  change (∑ y, a.matrix (e.symm x) (e.symm y) * v (e.symm y)) +
    a.offset (e.symm x) = (∑ y, a.matrix (e.symm x) y * v y) + a.offset (e.symm x)
  exact congrArg (fun z => z + a.offset (e.symm x))
    (e.symm.sum_comp (fun y => a.matrix (e.symm x) y * v y))

def reindexAutomaton [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var') :
    LinearHybridAutomaton Loc Var' Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := A.observable
  invariant := fun q => mapConstraint (reindexExpression e) (A.invariant q)
  lowerRate := fun q x => A.lowerRate q (e.symm x)
  upperRate := fun q x => A.upperRate q (e.symm x)
  rateBounds := fun q x => A.rateBounds q (e.symm x)
  edge := fun k =>
    { source := (A.edge k).source
      guard := mapConstraint (reindexExpression e) (A.edge k).guard
      label := (A.edge k).label
      assignment := reindexAssignment e (A.edge k).assignment
      target := (A.edge k).target }

def reindexConfig (e : Var ≃ Var') (c : LHAConfig Loc Var) : LHAConfig Loc Var' :=
  ⟨c.location, reindexValuation e c.valuation⟩

def reindexSegment (e : Var ≃ Var') (s : LHASegment Var EdgeId) :
    LHASegment Var' EdgeId :=
  ⟨s.duration, s.nonnegative, reindexValuation e s.slope, s.edge⟩

theorem reindexValuation_injective (e : Var ≃ Var') :
    Function.Injective (reindexValuation e) := by
  intro v v' h
  funext x
  have hx := congrFun h (e x)
  simpa [reindexValuation] using hx

theorem advance_reindex (e : Var ≃ Var') (v slope : LHValuation Var) (duration : ℝ) :
    advanceAtSlope (reindexValuation e v) (reindexValuation e slope) duration =
      reindexValuation e (advanceAtSlope v slope duration) := rfl

theorem reindexConstraint_eval [Fintype Var] [Fintype Var']
    (e : Var ≃ Var') (p : LinearConstraint Var) (v : LHValuation Var) :
    (mapConstraint (reindexExpression e) p).eval (reindexValuation e v) ↔ p.eval v :=
  mapConstraint_eval _ _ _ _ (fun p => reindexExpression_eval e p v)

theorem reindex_continuous_iff [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (q : Loc) (v slope : LHValuation Var) (duration : ℝ) :
    LHAContinuous (reindexAutomaton A e) q (reindexValuation e v) duration
      (reindexValuation e slope) ↔ LHAContinuous A q v duration slope := by
  have hr : AdmissibleSlope (reindexAutomaton A e) q (reindexValuation e slope) ↔
      AdmissibleSlope A q slope := by
    constructor
    · intro h x
      simpa [reindexAutomaton, reindexValuation] using h (e x)
    · intro h x
      exact h (e.symm x)
  simp only [LHAContinuous, hr, advance_reindex]
  change (0 ≤ duration ∧ AdmissibleSlope A q slope ∧
    ∀ u, 0 ≤ u → u ≤ duration →
      (mapConstraint (reindexExpression e) (A.invariant q)).eval
        (reindexValuation e (advanceAtSlope v slope u))) ↔ _
  simp only [reindexConstraint_eval]

theorem reindex_step_iff [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (c c' : LHAConfig Loc Var) (s : LHASegment Var EdgeId) :
    LHASegmentStep (reindexAutomaton A e) (reindexConfig e c)
      (reindexSegment e s) (reindexConfig e c') ↔ LHASegmentStep A c s c' := by
  have hv : reindexValuation e c'.valuation =
      reindexValuation e ((A.edge s.edge).assignment.apply
        (advanceAtSlope c.valuation s.slope s.duration)) ↔
      c'.valuation = (A.edge s.edge).assignment.apply
        (advanceAtSlope c.valuation s.slope s.duration) :=
    (reindexValuation_injective e).eq_iff
  change (LHAContinuous (reindexAutomaton A e) c.location
      (reindexValuation e c.valuation) s.duration (reindexValuation e s.slope) ∧
    (A.edge s.edge).source = c.location ∧
    (mapConstraint (reindexExpression e) (A.edge s.edge).guard).eval
      (advanceAtSlope (reindexValuation e c.valuation) (reindexValuation e s.slope) s.duration) ∧
    c'.location = (A.edge s.edge).target ∧
    reindexValuation e c'.valuation =
      (reindexAssignment e (A.edge s.edge).assignment).apply
        (advanceAtSlope (reindexValuation e c.valuation) (reindexValuation e s.slope) s.duration) ∧
    (mapConstraint (reindexExpression e) (A.invariant c'.location)).eval
      (reindexValuation e c'.valuation)) ↔ _
  simp only [reindex_continuous_iff, advance_reindex, reindexConstraint_eval,
    reindexAssignment_apply, hv]
  rfl

@[simp] theorem reindex_observed_duration [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (s : LHASegment Var EdgeId) :
    segmentObservedDuration (reindexAutomaton A e) (reindexSegment e s) =
      segmentObservedDuration A s := rfl

theorem reindex_runs [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (h : LHAObservedRuns A c t w c' t') :
    LHAObservedRuns (reindexAutomaton A e) (reindexConfig e c) t w
      (reindexConfig e c') t' := by
  induction h with
  | nil => exact .nil _ _
  | silent s hs hl hrun ih =>
      exact .silent (reindexSegment e s) ((reindex_step_iff A e _ _ s).mpr hs) hl ih
  | visible s hs hl hrun ih =>
      exact .visible (reindexSegment e s) ((reindex_step_iff A e _ _ s).mpr hs) hl ih

def unindexConfig (e : Var ≃ Var') (c : LHAConfig Loc Var') : LHAConfig Loc Var :=
  ⟨c.location, fun x => c.valuation (e x)⟩

def unindexSegment (e : Var ≃ Var') (s : LHASegment Var' EdgeId) :
    LHASegment Var EdgeId := ⟨s.duration, s.nonnegative, fun x => s.slope (e x), s.edge⟩

@[simp] theorem reindex_unindex_config (e : Var ≃ Var') (c : LHAConfig Loc Var') :
    reindexConfig e (unindexConfig e c) = c := by
  apply config_ext
  · rfl
  funext x
  simp [reindexConfig, unindexConfig, reindexValuation]

@[simp] theorem reindex_unindex_segment (e : Var ≃ Var') (s : LHASegment Var' EdgeId) :
    reindexSegment e (unindexSegment e s) = s := by
  cases s with
  | mk duration hn slope edge =>
      have heq : reindexValuation e (fun x => slope (e x)) = slope := by
        funext x
        simp [reindexValuation]
      simp only [unindexSegment, reindexSegment, heq]

theorem unindex_runs [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (h : LHAObservedRuns (reindexAutomaton A e) c t w c' t') :
    LHAObservedRuns A (unindexConfig e c) t w (unindexConfig e c') t' := by
  induction h with
  | nil => exact .nil _ _
  | silent s hs hl hrun ih =>
      have hs' : LHASegmentStep A (unindexConfig e _) (unindexSegment e s)
          (unindexConfig e _) :=
        (reindex_step_iff A e _ _ _).mp (by simpa using hs)
      have hd : segmentObservedDuration A (unindexSegment e s) =
          segmentObservedDuration (reindexAutomaton A e) s := rfl
      apply LHAObservedRuns.silent (unindexSegment e s) hs' hl
      simpa only [hd] using ih
  | visible s hs hl hrun ih =>
      have hs' : LHASegmentStep A (unindexConfig e _) (unindexSegment e s)
          (unindexConfig e _) :=
        (reindex_step_iff A e _ _ _).mp (by simpa using hs)
      have hd : segmentObservedDuration A (unindexSegment e s) =
          segmentObservedDuration (reindexAutomaton A e) s := rfl
      exact LHAObservedRuns.visible (unindexSegment e s) hs' hl ih

theorem reindex_language_equivalence [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var') (w) :
    LHAAcceptsObserved (reindexAutomaton A e) w ↔ LHAAcceptsObserved A w := by
  constructor
  · rintro ⟨c, t, hr, ha⟩
    exact ⟨unindexConfig e c, t, unindex_runs A e hr, ha⟩
  · rintro ⟨c, t, hr, ha⟩
    exact ⟨reindexConfig e c, t, reindex_runs A e hr, ha⟩

theorem reindex_invariant_free [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (h : InvariantFree A) : InvariantFree (reindexAutomaton A e) := by
  intro q
  change mapConstraint (reindexExpression e) (A.invariant q) = .truth
  rw [h q]
  rfl

end
end LHA.General
