module

public import LHA.General.NormalizeFlow

@[expose] public section

namespace LHA.General

open LHA.Core
noncomputable section

def originalSegment (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (e : EdgeId) : LHASegment (WorkVar d) (WorkEdge A) :=
  ⟨0, le_rfl, 0, .inl e⟩

theorem normalize_discrete_transition
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    {e : EdgeId} {c c' : LHAConfig Loc (Fin d)} (he : CLDiscrete A e c c') :
    LHASegmentStep (normalizedLHA A)
      (boundaryConfig A c.location c.valuation) (originalSegment A e)
      (boundaryConfig A c'.location c'.valuation) := by
  obtain ⟨hs, hg, ht, hv, hi⟩ := he
  have hadv : advanceAtSlope (boundaryValuation c.valuation) 0 0 =
      boundaryValuation c.valuation := by
    funext i
    simp [advanceAtSlope]
  refine ⟨⟨le_rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, trivial⟩
  · intro i
    simp [normalizedLHA, boundaryConfig, workRate, originalSegment]
  · intro u _ _
    trivial
  · change Sum.inl (A.edge e).source = Sum.inl c.location
    rw [hs]
  · change (mapConstraint currentExpression
      (.and (A.edge e).guard
        ((A.invariant (A.edge e).target).precomposeAssignment (A.edge e).assignment))).eval
      (advanceAtSlope (boundaryValuation c.valuation) 0 0)
    rw [hadv, currentGuard_eval]
    refine ⟨hg, ?_⟩
    rw [LinearConstraint.eval_precomposeAssignment]
    simpa only [ht, hv, boundaryValuation, current_workValuation] using hi
  · change Sum.inl c'.location = Sum.inl (A.edge e).target
    rw [ht]
  · change boundaryValuation c'.valuation =
      (originalAssignment (A.edge e).assignment).apply
        (advanceAtSlope (boundaryValuation c.valuation) 0 0)
    rw [hadv, originalAssignment_apply]
    simpa only [boundaryValuation, current_workValuation] using congrArg boundaryValuation hv

theorem normalize_runs
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    {c c' : LHAConfig Loc (Fin d)} {t t' : ℝ} {w}
    (h : CLObservedRuns A c t w c' t') :
    LHAObservedRuns (normalizedLHA A)
      (boundaryConfig A c.location c.valuation) t w
      (boundaryConfig A c'.location c'.valuation) t' := by
  induction h with
  | nil => exact .nil _ _
  | flow duration slope hc hrun ih =>
      exact observedRuns_trans _
        (normalize_continuous_transition A _ _ slope duration hc _) ih
  | silent e he hl hrun ih =>
      apply LHAObservedRuns.silent (originalSegment A e)
        (normalize_discrete_transition A he) hl
      simpa [segmentObservedDuration, originalSegment, normalizedLHA, workEdge] using ih
  | @visible c c₁ c₂ t t' w a e he hl hrun ih =>
      have hd : segmentObservedDuration (normalizedLHA A) (originalSegment A e) = 0 := rfl
      have hr := LHAObservedRuns.visible (t := t) (originalSegment A e)
        (normalize_discrete_transition A he) hl
        (by simpa only [hd, add_zero] using ih)
      simpa only [hd, add_zero] using hr

end
end LHA.General
