module

public import LHA.Core.LHATimeScaling

/-!
# Removing convex location invariants

For the usual linear-hybrid semantics, a convex location invariant can be
moved to the guards.  The outgoing guard checks the invariant at the end of
the flow and, after substitution through the affine assignment, at the target
valuation.  Convexity then recovers invariant satisfaction at every
intermediate point.
-/

@[expose] public section

namespace LHA.Core

open Common.Queue
open LHA.Words

noncomputable section

def LinearExpression.precomposeAssignment [Fintype Var]
    (e : LinearExpression Var) (a : LinearAssignment Var) :
    LinearExpression Var where
  coefficient := fun y =>
    Finset.univ.sum fun x => e.coefficient x * a.matrix x y

def LinearExpression.assignmentOffset [Fintype Var]
    (e : LinearExpression Var) (a : LinearAssignment Var) : ℝ :=
  Finset.univ.sum fun x => e.coefficient x * a.offset x

theorem LinearExpression.eval_assignment [Fintype Var]
    (e : LinearExpression Var) (a : LinearAssignment Var)
    (v : LHValuation Var) :
    (e.precomposeAssignment a).eval v + e.assignmentOffset a =
      e.eval (a.apply v) := by
  simp only [LinearExpression.precomposeAssignment,
    LinearExpression.assignmentOffset, LinearExpression.eval,
    LinearAssignment.apply]
  calc
    (∑ y, (∑ x, e.coefficient x * a.matrix x y) * v y) +
        ∑ x, e.coefficient x * a.offset x =
      (∑ x, e.coefficient x * (∑ y, a.matrix x y * v y)) +
        ∑ x, e.coefficient x * a.offset x := by
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          ring
    _ = ∑ x, (e.coefficient x *
        (∑ y, a.matrix x y * v y) + e.coefficient x * a.offset x) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ x, (e.coefficient x *
        ((∑ y, a.matrix x y * v y) + a.offset x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          ring

def LinearConstraint.precomposeAssignment [Fintype Var]
    (a : LinearAssignment Var) : LinearConstraint Var → LinearConstraint Var
  | .truth => .truth
  | .lt e k => .lt (e.precomposeAssignment a) (k - e.assignmentOffset a)
  | .eq e k => .eq (e.precomposeAssignment a) (k - e.assignmentOffset a)
  | .gt e k => .gt (e.precomposeAssignment a) (k - e.assignmentOffset a)
  | .not p => .not (p.precomposeAssignment a)
  | .and p q => .and (p.precomposeAssignment a) (q.precomposeAssignment a)
  | .or p q => .or (p.precomposeAssignment a) (q.precomposeAssignment a)

theorem LinearConstraint.eval_precomposeAssignment [Fintype Var]
    (p : LinearConstraint Var) (a : LinearAssignment Var)
    (v : LHValuation Var) :
    (p.precomposeAssignment a).eval v ↔ p.eval (a.apply v) := by
  induction p with
  | truth => simp [LinearConstraint.precomposeAssignment, LinearConstraint.eval]
  | lt e k =>
      simp only [LinearConstraint.precomposeAssignment, LinearConstraint.eval]
      rw [← e.eval_assignment a v]
      constructor <;> intro h <;> linarith
  | eq e k =>
      simp only [LinearConstraint.precomposeAssignment, LinearConstraint.eval]
      rw [← e.eval_assignment a v]
      constructor <;> intro h <;> linarith
  | gt e k =>
      simp only [LinearConstraint.precomposeAssignment, LinearConstraint.eval]
      rw [← e.eval_assignment a v]
      constructor <;> intro h <;> linarith
  | not p ih => simp [LinearConstraint.precomposeAssignment,
      LinearConstraint.eval, ih]
  | and p q ihp ihq => simp [LinearConstraint.precomposeAssignment,
      LinearConstraint.eval, ihp, ihq]
  | or p q ihp ihq => simp [LinearConstraint.precomposeAssignment,
      LinearConstraint.eval, ihp, ihq]

/-- Every segment whose endpoints satisfy the location invariant remains in
the invariant throughout the segment.  Polyhedral location invariants have
this property. -/
def EndpointConvexInvariants [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) : Prop :=
  ∀ q v slope d,
    0 ≤ d → AdmissibleSlope A q slope →
    (A.invariant q).eval v →
    (A.invariant q).eval (advanceAtSlope v slope d) →
    ∀ u, 0 ≤ u → u ≤ d →
      (A.invariant q).eval (advanceAtSlope v slope u)

def invariantRemovedLHA [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LinearHybridAutomaton Loc Var Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := A.observable
  invariant := fun _ => .truth
  lowerRate := A.lowerRate
  upperRate := A.upperRate
  rateBounds := A.rateBounds
  edge := fun e =>
    { source := (A.edge e).source
      guard := .and (A.edge e).guard
        (.and (A.invariant (A.edge e).source)
          ((A.invariant (A.edge e).target).precomposeAssignment
            (A.edge e).assignment))
      label := (A.edge e).label
      assignment := (A.edge e).assignment
      target := (A.edge e).target }

theorem invariantRemovedLHA_free [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    InvariantFree (invariantRemovedLHA A) := by
  intro q
  rfl

theorem segmentObservedDuration_invariantRemoved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (s : LHASegment Var EdgeId) :
    segmentObservedDuration (invariantRemovedLHA A) s =
      segmentObservedDuration A s := by
  simp only [segmentObservedDuration, invariantRemovedLHA]
  by_cases h : A.observable (A.edge s.edge).source = true <;> simp [h]

theorem segmentStep_to_invariantRemoved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hstep : LHASegmentStep A cfg s cfg') :
    LHASegmentStep (invariantRemovedLHA A) cfg s cfg' := by
  rcases hstep with ⟨⟨hd, hslope, hinvariant⟩, hsource, hguard,
    htarget, hvaluation, htargetInvariant⟩
  have hsourceEnd := hinvariant s.duration hd le_rfl
  refine ⟨⟨hd, hslope, ?_⟩, hsource, ?_, htarget, hvaluation, ?_⟩
  · intro u hu0 hud
    trivial
  · change (A.edge s.edge).guard.eval
      (advanceAtSlope cfg.valuation s.slope s.duration) ∧
      (A.invariant (A.edge s.edge).source).eval
        (advanceAtSlope cfg.valuation s.slope s.duration) ∧
      ((A.invariant (A.edge s.edge).target).precomposeAssignment
        (A.edge s.edge).assignment).eval
        (advanceAtSlope cfg.valuation s.slope s.duration)
    refine ⟨hguard, ?_, ?_⟩
    · simpa [hsource] using hsourceEnd
    · rw [LinearConstraint.eval_precomposeAssignment]
      rw [← hvaluation, ← htarget]
      exact htargetInvariant
  · trivial

theorem segmentStep_of_invariantRemoved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hconvex : EndpointConvexInvariants A)
    (hsourceInvariant : (A.invariant cfg.location).eval cfg.valuation)
    (hstep : LHASegmentStep (invariantRemovedLHA A) cfg s cfg') :
    LHASegmentStep A cfg s cfg' := by
  rcases hstep with ⟨⟨hd, hslope, _⟩, hsource,
    ⟨hguard, hsourceEnd, htargetPre⟩, htarget, hvaluation, _⟩
  change (A.edge s.edge).source = cfg.location at hsource
  change cfg'.location = (A.edge s.edge).target at htarget
  change cfg'.valuation = (A.edge s.edge).assignment.apply
    (advanceAtSlope cfg.valuation s.slope s.duration) at hvaluation
  have htargetInvariant : (A.invariant cfg'.location).eval cfg'.valuation := by
    rw [LinearConstraint.eval_precomposeAssignment] at htargetPre
    rw [hvaluation, htarget]
    exact htargetPre
  have hpath : ∀ u, 0 ≤ u → u ≤ s.duration →
      (A.invariant cfg.location).eval
        (advanceAtSlope cfg.valuation s.slope u) := by
    apply hconvex cfg.location cfg.valuation s.slope s.duration
      hd hslope hsourceInvariant
    rw [← hsource]
    exact hsourceEnd
  exact ⟨⟨hd, hslope, hpath⟩, hsource, hguard,
    htarget, hvaluation, htargetInvariant⟩

theorem observedRuns_to_invariantRemoved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (h : LHAObservedRuns A cfg t w cfg' t') :
    LHAObservedRuns (invariantRemovedLHA A) cfg t w cfg' t' := by
  induction h with
  | nil cfg t => exact LHAObservedRuns.nil _ _
  | silent s hstep hlabel hrun ih =>
      have hstep' := segmentStep_to_invariantRemoved A hstep
      have hlabel' : ((invariantRemovedLHA A).edge s.edge).label = none := by
        exact hlabel
      have ih' := ih
      rw [← segmentObservedDuration_invariantRemoved] at ih'
      exact LHAObservedRuns.silent s hstep' hlabel' ih'
  | visible s hstep hlabel hrun ih =>
      rename_i cfg0 cfg1 cfg2 t0 t1 w0 label
      have hstep' := segmentStep_to_invariantRemoved A hstep
      have hlabel' : ((invariantRemovedLHA A).edge s.edge).label =
          some label := by
        exact hlabel
      have ih' := ih
      rw [← segmentObservedDuration_invariantRemoved] at ih'
      exact LHAObservedRuns.visible s hstep' hlabel' ih'

theorem observedRuns_of_invariantRemoved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hconvex : EndpointConvexInvariants A)
    (hsourceInvariant : (A.invariant cfg.location).eval cfg.valuation)
    (h : LHAObservedRuns (invariantRemovedLHA A) cfg t w cfg' t') :
    LHAObservedRuns A cfg t w cfg' t' := by
  induction h with
  | nil cfg t => exact LHAObservedRuns.nil _ _
  | silent s hstep hlabel hrun ih =>
      have hstep' := segmentStep_of_invariantRemoved A hconvex
        hsourceInvariant hstep
      have htargetInvariant := hstep'.2.2.2.2.2
      have hrun' := ih htargetInvariant
      rw [segmentObservedDuration_invariantRemoved] at hrun'
      exact LHAObservedRuns.silent s hstep' hlabel hrun'
  | visible s hstep hlabel hrun ih =>
      have hstep' := segmentStep_of_invariantRemoved A hconvex
        hsourceInvariant hstep
      have htargetInvariant := hstep'.2.2.2.2.2
      have hrun' := ih htargetInvariant
      rw [segmentObservedDuration_invariantRemoved] at hrun'
      exact LHAObservedRuns.visible s hstep' hlabel hrun'

theorem acceptsObserved_invariantRemoved_iff [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hconvex : EndpointConvexInvariants A)
    (hinitial : (A.invariant A.initial).eval lhaZeroValuation)
    (w : AbsoluteTimedWord Label) :
    LHAAcceptsObserved (invariantRemovedLHA A) w ↔
      LHAAcceptsObserved A w := by
  constructor
  · rintro ⟨final, tFinal, hrun, haccept⟩
    exact ⟨final, tFinal,
      observedRuns_of_invariantRemoved A hconvex hinitial hrun, haccept⟩
  · rintro ⟨final, tFinal, hrun, haccept⟩
    exact ⟨final, tFinal, observedRuns_to_invariantRemoved A hrun, haccept⟩

def LHAObservedLanguage [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    Set (AbsoluteTimedWord Label) :=
  {w | LHAAcceptsObserved A w}

theorem observedLanguage_invariantRemoved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hconvex : EndpointConvexInvariants A)
    (hinitial : (A.invariant A.initial).eval lhaZeroValuation) :
    LHAObservedLanguage (invariantRemovedLHA A) =
      LHAObservedLanguage A := by
  ext w
  exact acceptsObserved_invariantRemoved_iff A hconvex hinitial w

theorem sourceInvariant_of_nonempty_observedRun [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (hw : w ≠ []) (h : LHAObservedRuns A cfg t w cfg' t') :
    (A.invariant cfg.location).eval cfg.valuation := by
  cases h with
  | nil => exact (hw rfl).elim
  | silent s hstep hlabel hrun =>
      have hi := hstep.1.2.2 0 le_rfl hstep.1.1
      have hz : advanceAtSlope cfg.valuation s.slope 0 = cfg.valuation := by
        funext x
        simp [advanceAtSlope]
      rw [hz] at hi
      exact hi
  | visible s hstep hlabel hrun =>
      have hi := hstep.1.2.2 0 le_rfl hstep.1.1
      have hz : advanceAtSlope cfg.valuation s.slope 0 = cfg.valuation := by
        funext x
        simp [advanceAtSlope]
      rw [hz] at hi
      exact hi

theorem initialInvariant_of_defines [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ)
    (hdefines : DefinesStrictScheduleMaxLat A δ) :
    (A.invariant A.initial).eval lhaZeroValuation := by
  let arr : Fin 1 → ℝ := fun _ => 0
  let dep : Fin 1 → ℝ := fun _ => δ
  have harr : StrictSchedule arr := by
    intro i j hij
    omega
  have hdep : StrictSchedule dep := by
    intro i j hij
    omega
  have harr0 : ∀ i, 0 ≤ arr i := by intro i; simp [arr]
  have hdep0 : ∀ i, 0 ≤ dep i := by intro i; simp [dep, hδ.le]
  have hcross : ∀ i j, arr i < dep j := by
    intro i j
    simpa [arr, dep] using hδ
  have hdeadline : DeadlineBound arr dep δ := by
    intro i
    simp [arr, dep]
  have hmax : MaxLat (scheduleTrace arr dep) δ :=
    (scheduleTrace_maxLat_iff hδ.le harr0 harr hdep).mpr hdeadline
  obtain ⟨final, tFinal, hrun, haccept⟩ :=
    (hdefines 1 arr dep harr hdep harr0 hdep0 hcross).mpr hmax
  apply sourceInvariant_of_nonempty_observedRun A _ hrun
  simp [absoluteQueueWord, absoluteSchedule]

theorem invariantRemovedLHA_defines [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (δ : ℝ) (hδ : 0 < δ)
    (hconvex : EndpointConvexInvariants A)
    (hdefines : DefinesStrictScheduleMaxLat A δ) :
    DefinesStrictScheduleMaxLat (invariantRemovedLHA A) δ := by
  have hinitial := initialInvariant_of_defines A δ hδ hdefines
  intro n arr dep harr hdep harr0 hdep0 hcross
  exact (acceptsObserved_invariantRemoved_iff A hconvex hinitial _).trans
    (hdefines n arr dep harr hdep harr0 hdep0 hcross)

theorem convexLHA_not_defines_fixedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hconvex : EndpointConvexInvariants A)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesStrictScheduleMaxLat A δ := by
  intro hdefines
  exact invariantFreeLHA_not_defines_fixedMaxLat
    (invariantRemovedLHA A) (invariantRemovedLHA_free A) δ hδ
    (invariantRemovedLHA_defines A δ hδ hconvex hdefines)

end

end LHA.Core
