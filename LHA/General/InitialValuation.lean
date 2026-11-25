module

public import LHA.General.Separation

/-!
# Arbitrary fixed initial valuations

The substitution nu = z + v0 turns a fixed initial valuation into zero.
It preserves guards, invariants, rates, observed timestamps, and acceptance.
-/

@[expose] public section

namespace LHA.General

open LHA.Core Common.Labels

noncomputable section

def translationAssignment [DecidableEq Var] (v0 : LHValuation Var) :
    LinearAssignment Var where
  matrix := fun x y => if y = x then 1 else 0
  offset := v0

@[simp] theorem translationAssignment_apply [Fintype Var] [DecidableEq Var]
    (v0 v : LHValuation Var) :
    (translationAssignment v0).apply v = v + v0 := by
  funext x
  simp [translationAssignment, LinearAssignment.apply]

def shiftedAssignment [Fintype Var] (v0 : LHValuation Var)
    (a : LinearAssignment Var) : LinearAssignment Var where
  matrix := a.matrix
  offset := fun x => a.apply v0 x - v0 x

theorem shiftedAssignment_apply [Fintype Var]
    (v0 : LHValuation Var) (a : LinearAssignment Var) (v : LHValuation Var) :
    (shiftedAssignment v0 a).apply v + v0 = a.apply (v + v0) := by
  funext x
  simp only [shiftedAssignment, LinearAssignment.apply, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]
  ring

def shiftedAutomaton [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var) :
    LinearHybridAutomaton Loc Var Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := A.observable
  invariant := fun q => (A.invariant q).precomposeAssignment (translationAssignment v0)
  lowerRate := A.lowerRate
  upperRate := A.upperRate
  rateBounds := A.rateBounds
  edge := fun e =>
    { source := (A.edge e).source
      target := (A.edge e).target
      label := (A.edge e).label
      guard := (A.edge e).guard.precomposeAssignment (translationAssignment v0)
      assignment := shiftedAssignment v0 (A.edge e).assignment }

@[simp] theorem observedDelay_shifted [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (q : Loc) (duration : ℝ) :
    observedDelay (shiftedAutomaton A v0) q duration = observedDelay A q duration := rfl

def shiftConfig (v0 : LHValuation Var) (c : LHAConfig Loc Var) : LHAConfig Loc Var :=
  ⟨c.location, c.valuation + v0⟩

def unshiftConfig (v0 : LHValuation Var) (c : LHAConfig Loc Var) : LHAConfig Loc Var :=
  ⟨c.location, c.valuation - v0⟩

@[simp] theorem shift_unshift (v0 : LHValuation Var) (c : LHAConfig Loc Var) :
    shiftConfig v0 (unshiftConfig v0 c) = c := by
  cases c
  simp [shiftConfig, unshiftConfig]

@[simp] theorem unshift_shift (v0 : LHValuation Var) (c : LHAConfig Loc Var) :
    unshiftConfig v0 (shiftConfig v0 c) = c := by
  cases c
  simp [shiftConfig, unshiftConfig]

theorem shift_advance (v0 v slope : LHValuation Var) (duration : ℝ) :
    advanceAtSlope v slope duration + v0 =
      advanceAtSlope (v + v0) slope duration := by
  funext x
  simp only [advanceAtSlope, Pi.add_apply]
  ring

theorem shifted_continuous_iff [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (q : Loc) (v slope : LHValuation Var) (duration : ℝ) :
    LHAContinuous (shiftedAutomaton A v0) q v duration slope ↔
      LHAContinuous A q (v + v0) duration slope := by
  simp only [LHAContinuous, AdmissibleSlope, shiftedAutomaton,
    LinearConstraint.eval_precomposeAssignment, translationAssignment_apply, shift_advance]

theorem shifted_discrete_iff [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (e : EdgeId) (c c' : LHAConfig Loc Var) :
    CLDiscrete (shiftedAutomaton A v0) e c c' ↔
      CLDiscrete A e (shiftConfig v0 c) (shiftConfig v0 c') := by
  change ((A.edge e).source = c.location ∧
    ((A.edge e).guard.precomposeAssignment (translationAssignment v0)).eval c.valuation ∧
    c'.location = (A.edge e).target ∧
    c'.valuation = (shiftedAssignment v0 (A.edge e).assignment).apply c.valuation ∧
    ((A.invariant c'.location).precomposeAssignment (translationAssignment v0)).eval
      c'.valuation) ↔ _
  simp only [CLDiscrete, shiftConfig, LinearConstraint.eval_precomposeAssignment,
    translationAssignment_apply]
  have heq : c'.valuation = (shiftedAssignment v0 (A.edge e).assignment).apply c.valuation ↔
      c'.valuation + v0 = (A.edge e).assignment.apply (c.valuation + v0) := by
    rw [← shiftedAssignment_apply]
    exact add_right_cancel_iff.symm
  rw [heq]

theorem shift_runs [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (h : CLObservedRuns (shiftedAutomaton A v0) c t w c' t') :
    CLObservedRuns A (shiftConfig v0 c) t w (shiftConfig v0 c') t' := by
  induction h with
  | nil => exact .nil _ _
  | @flow c c' t t' w duration slope hc hrun ih =>
      apply CLObservedRuns.flow duration slope
        ((shifted_continuous_iff A v0 _ _ _ _).mp hc)
      simpa only [shiftConfig, shift_advance, observedDelay_shifted] using ih
  | silent e he hl hrun ih =>
      exact .silent e ((shifted_discrete_iff A v0 e _ _).mp he) hl ih
  | visible e he hl hrun ih =>
      exact .visible e ((shifted_discrete_iff A v0 e _ _).mp he) hl ih

theorem unshift_runs [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (h : CLObservedRuns A c t w c' t') :
    CLObservedRuns (shiftedAutomaton A v0)
      (unshiftConfig v0 c) t w (unshiftConfig v0 c') t' := by
  induction h with
  | nil => exact .nil _ _
  | @flow c c' t t' w duration slope hc hrun ih =>
      have hc' : LHAContinuous (shiftedAutomaton A v0) c.location
          (c.valuation - v0) duration slope := by
        apply (shifted_continuous_iff A v0 _ _ _ _).mpr
        simpa only [sub_add_cancel] using hc
      apply CLObservedRuns.flow duration slope hc'
      have hadv : advanceAtSlope c.valuation slope duration - v0 =
          advanceAtSlope (c.valuation - v0) slope duration := by
        funext x
        simp only [advanceAtSlope, Pi.sub_apply]
        ring
      simpa only [unshiftConfig, hadv, observedDelay_shifted] using ih
  | silent e he hl hrun ih =>
      have he' := (shifted_discrete_iff A v0 e (unshiftConfig v0 _)
        (unshiftConfig v0 _)).mpr (by simpa only [shift_unshift] using he)
      exact .silent e he' hl ih
  | visible e he hl hrun ih =>
      have he' := (shifted_discrete_iff A v0 e (unshiftConfig v0 _)
        (unshiftConfig v0 _)).mpr (by simpa only [shift_unshift] using he)
      exact .visible e he' hl ih

def CLAcceptsFrom [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ c t, CLObservedRuns A ⟨A.initial, v0⟩ 0 w c t ∧ A.accepting c.location

theorem shifted_language_equivalence [Fintype Var] [DecidableEq Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (v0 : LHValuation Var)
    (w : AbsoluteTimedWord Label) :
    CLAcceptsObserved (shiftedAutomaton A v0) w ↔ CLAcceptsFrom A v0 w := by
  constructor
  · rintro ⟨c, t, hr, ha⟩
    refine ⟨shiftConfig v0 c, t, ?_, ha⟩
    have hz : (lhaZeroValuation : LHValuation Var) + v0 = v0 := by
      funext x; simp [lhaZeroValuation]
    have h := shift_runs A v0 hr
    change CLObservedRuns A ⟨A.initial, lhaZeroValuation + v0⟩ 0 w _ t at h
    rwa [hz] at h
  · rintro ⟨c, t, hr, ha⟩
    refine ⟨unshiftConfig v0 c, t, ?_, ha⟩
    change CLObservedRuns (shiftedAutomaton A v0)
      ⟨A.initial, (0 : LHValuation Var)⟩ 0 w _ t
    simpa only [unshiftConfig, sub_self] using unshift_runs A v0 hr

theorem arbitraryInitialLHA_not_expresses_maxLat
    [Fintype Loc] [Fintype Var] [DecidableEq Var] [Countable EdgeId]
    (A : LinearHybridAutomaton Loc Var QueueLabel EdgeId) (v0 : LHValuation Var)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ (∀ n (arr dep : Fin n → ℝ),
      LHA.Words.StrictSchedule arr → LHA.Words.StrictSchedule dep →
      (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) → (∀ i j, arr i < dep j) →
      (CLAcceptsFrom A v0 (absoluteQueueWord arr dep) ↔
        Common.Queue.MaxLat (LHA.Words.scheduleTrace arr dep) δ)) := by
  intro h
  apply unrestrictedFiniteLHA_not_expresses_maxLat (shiftedAutomaton A v0) δ hδ
  intro n arr dep ha hd ha0 hd0 hcross
  exact (shifted_language_equivalence A v0 _).trans (h n arr dep ha hd ha0 hd0 hcross)

end
end LHA.General
