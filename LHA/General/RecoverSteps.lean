module

public import LHA.General.NormalizeRuns

@[expose] public section

namespace LHA.General
open LHA.Core
noncomputable section

theorem config_ext {c c' : LHAConfig Loc Var}
    (hq : c.location = c'.location) (hv : c.valuation = c'.valuation) : c = c' := by
  cases c
  cases c'
  simp_all

inductive Represents (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) :
    LHAConfig (WorkLoc A) (WorkVar d) → LHAConfig Loc (Fin d) → Prop
  | boundary (q v) : Represents A (boundaryConfig A q v) ⟨q, v⟩
  | flow (piece : PieceIndex A) (v) :
      Represents A (flowConfig A piece v v 0) ⟨piece.1, v⟩

theorem boundary_slope_zero
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (q : Loc)
    (slope : LHValuation (WorkVar d))
    (hr : AdmissibleSlope (normalizedLHA A) (.inl q) slope) : slope = 0 := by
  funext i
  have h := hr i
  change 0 ≤ slope i ∧ slope i ≤ 0 at h
  exact le_antisymm h.2 h.1

theorem flow_slope_canonical
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId) (piece : PieceIndex A)
    (slope : LHValuation (WorkVar d))
    (hr : AdmissibleSlope (normalizedLHA A) (.inr piece) slope) :
    slope = workSlope (currentValuation slope) ∧
      AdmissibleSlope A piece.1 (currentValuation slope) := by
  constructor
  · funext i
    cases i with
    | none =>
        have h := hr none
        change 1 ≤ slope none ∧ slope none ≤ 1 at h
        exact le_antisymm h.2 h.1
    | some bx =>
        rcases bx with ⟨b, x⟩
        cases b
        · have h := hr (some (false, x))
          change 0 ≤ slope (some (false, x)) ∧ slope (some (false, x)) ≤ 0 at h
          exact le_antisymm h.2 h.1
        · rfl
  · intro x
    exact hr (some (true, x))

def stepWord [Fintype Var] (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (s : LHASegment Var EdgeId) (t : ℝ) : AbsoluteTimedWord Label :=
  match (A.edge s.edge).label with
  | none => []
  | some a => [⟨t + segmentObservedDuration A s, a⟩]

theorem recover_segment
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    {c c' : LHAConfig (WorkLoc A) (WorkVar d)}
    {o : LHAConfig Loc (Fin d)} {s : LHASegment (WorkVar d) (WorkEdge A)}
    (hrep : Represents A c o) (hs : LHASegmentStep (normalizedLHA A) c s c') (t : ℝ) :
    ∃ o', Represents A c' o' ∧
      CLObservedRuns A o t (stepWord (normalizedLHA A) s t) o'
        (t + segmentObservedDuration (normalizedLHA A) s) := by
  obtain ⟨hc, hsource, hguard, htarget, hvalue, _⟩ := hs
  cases hrep with
  | boundary q v =>
      have hz := boundary_slope_zero A q s.slope hc.2.1
      have hadv : advanceAtSlope (boundaryValuation v) s.slope s.duration =
          boundaryValuation v := by
        rw [hz]
        funext i
        simp [advanceAtSlope]
      cases he : s.edge with
      | inl e =>
          have hq : (A.edge e).source = q := by
            simpa [normalizedLHA, workEdge, he, boundaryConfig] using hsource
          have hg : (A.edge e).guard.eval v ∧
              (A.invariant (A.edge e).target).eval ((A.edge e).assignment.apply v) := by
            rw [he] at hguard
            change (mapConstraint currentExpression _).eval
              (advanceAtSlope (boundaryValuation v) s.slope s.duration) at hguard
            rw [hadv, currentGuard_eval] at hguard
            simpa [boundaryValuation, LinearConstraint.eval,
              LinearConstraint.eval_precomposeAssignment] using hguard
          have hcfg : c' = boundaryConfig A (A.edge e).target
              ((A.edge e).assignment.apply v) := by
            apply config_ext
            · simpa [normalizedLHA, workEdge, he, boundaryConfig] using htarget
            · change c'.valuation = boundaryValuation _
              rw [he] at hvalue
              change c'.valuation = (originalAssignment _).apply
                (advanceAtSlope (boundaryValuation v) s.slope s.duration) at hvalue
              rw [hadv, originalAssignment_apply] at hvalue
              simpa [boundaryValuation] using hvalue
          have hd : segmentObservedDuration (normalizedLHA A) s = 0 := by
            simp [segmentObservedDuration, normalizedLHA, workEdge, he]
          let o' : LHAConfig Loc (Fin d) :=
            ⟨(A.edge e).target, (A.edge e).assignment.apply v⟩
          have hdisc : CLDiscrete A e ⟨q, v⟩ o' := ⟨hq, hg.1, rfl, rfl, hg.2⟩
          refine ⟨o', ?_, ?_⟩
          · rw [hcfg]
            exact .boundary _ _
          · rw [hd, add_zero]
            simp only [stepWord, hd, add_zero, he]
            change CLObservedRuns A ⟨q, v⟩ t
              (match (A.edge e).label with | none => [] | some a => [⟨t, a⟩]) o' t
            cases hl : (A.edge e).label with
            | none => exact .silent e hdisc hl (.nil _ _)
            | some a => exact .visible e hdisc hl (.nil _ _)
      | inr bp =>
          rcases bp with ⟨b, piece⟩
          cases b
          · have hq : piece.1 = q := by
              simpa [normalizedLHA, workEdge, he, boundaryConfig] using hsource
            have hcfg : c' = flowConfig A piece v v 0 := by
              apply config_ext
              · simpa [normalizedLHA, workEdge, he, flowConfig] using htarget
              · change c'.valuation = workValuation v v 0
                rw [he] at hvalue
                change c'.valuation = enterAssignment.apply
                  (advanceAtSlope (boundaryValuation v) s.slope s.duration) at hvalue
                rw [hadv, enterAssignment_apply] at hvalue
                simpa [boundaryValuation] using hvalue
            have hd : segmentObservedDuration (normalizedLHA A) s = 0 := by
              simp [segmentObservedDuration, normalizedLHA, workEdge, he]
            refine ⟨⟨q, v⟩, ?_, ?_⟩
            · rw [hcfg, ← hq]
              exact .flow _ _
            · rw [hd, add_zero]
              simpa [stepWord, normalizedLHA, workEdge, he] using
                (CLObservedRuns.nil (A := A) ⟨q, v⟩ t)
          · simp [normalizedLHA, workEdge, he, boundaryConfig] at hsource
  | flow piece v =>
      obtain ⟨hrw, hr⟩ := flow_slope_canonical A piece s.slope hc.2.1
      have hadv : advanceAtSlope (workValuation v v 0) s.slope s.duration =
          workValuation v (advanceAtSlope v (currentValuation s.slope) s.duration)
            s.duration := by
        rw [hrw]
        exact advance_workValuation _ _ _
      cases he : s.edge with
      | inl e => simp [normalizedLHA, workEdge, he, flowConfig] at hsource
      | inr bp =>
          rcases bp with ⟨b, piece'⟩
          cases b
          · simp [normalizedLHA, workEdge, he, flowConfig] at hsource
          · have hp : piece' = piece := by
              simpa [normalizedLHA, workEdge, he, flowConfig] using hsource
            subst piece'
            let finish := advanceAtSlope v (currentValuation s.slope) s.duration
            let work := workValuation v finish s.duration
            have hg : (exitGuard A piece).eval work := by
              rw [he] at hguard
              change (exitGuard A piece).eval
                (advanceAtSlope (workValuation v v 0) s.slope s.duration) at hguard
              rwa [hadv] at hguard
            have hb : ∀ x, A.lowerRate piece.1 x * work none ≤ valuationChange work x ∧
                valuationChange work x ≤ A.upperRate piece.1 x * work none := by
              intro x
              have h := hr x
              change A.lowerRate piece.1 x * s.duration ≤
                (v x + currentValuation s.slope x * s.duration) - v x ∧
                (v x + currentValuation s.slope x * s.duration) - v x ≤
                  A.upperRate piece.1 x * s.duration
              constructor <;> nlinarith [s.nonnegative]
            obtain ⟨slope, hflow, hend⟩ := exitGuard_produces_original_segment
              A piece work s.nonnegative hb hg
            have hcfg : c' = boundaryConfig A piece.1 finish := by
              apply config_ext
              · simpa [normalizedLHA, workEdge, he, boundaryConfig] using htarget
              · change c'.valuation = boundaryValuation finish
                rw [he] at hvalue
                change c'.valuation = clearAssignment.apply
                  (advanceAtSlope (workValuation v v 0) s.slope s.duration) at hvalue
                simpa [hadv, clearAssignment_apply] using hvalue
            have hd : segmentObservedDuration (normalizedLHA A) s =
                observedDelay A piece.1 s.duration := by
              simp [segmentObservedDuration, observedDelay, normalizedLHA, workEdge, he]
            refine ⟨⟨piece.1, finish⟩, ?_, ?_⟩
            · rw [hcfg]
              exact .boundary _ _
            · rw [hd]
              simp only [stepWord, he]
              change CLObservedRuns A ⟨piece.1, v⟩ t [] ⟨piece.1, finish⟩
                (t + observedDelay A piece.1 s.duration)
              apply CLObservedRuns.flow s.duration slope hflow
              change finish = advanceAtSlope v slope s.duration at hend
              rw [← hend]
              exact .nil _ _

end
end LHA.General
