module

public import LHA.Core.AffineLHAEncoding

/-!
# Extracting affine witnesses from observed LHA runs

An observed run retains the actual finite segment list.  Its durations and
variable increments supply the witness coordinates used by the affine-cell
argument.
-/

@[expose] public section

namespace LHA.Core

noncomputable section

theorem observedRuns_iff_segments [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHAObservedRuns A c t w c' t' ↔
      ∃ run,
        LHARuns A c run c' ∧
        projectAbsoluteFrom A t run = w ∧
        observedEnd A t run = t' := by
  constructor
  · intro h
    induction h with
    | nil c t => exact ⟨[], LHARuns.nil c, rfl, rfl⟩
    | silent s hstep hlabel hrun ih =>
        obtain ⟨run, hruns, hproject, hend⟩ := ih
        refine ⟨s :: run, LHARuns.cons hstep hruns, ?_, ?_⟩
        · simp only [projectAbsoluteFrom, hlabel]
          exact hproject
        · simp only [observedEnd]
          exact hend
    | visible s hstep hlabel hrun ih =>
        obtain ⟨run, hruns, hproject, hend⟩ := ih
        refine ⟨s :: run, LHARuns.cons hstep hruns, ?_, ?_⟩
        · simp only [projectAbsoluteFrom, hlabel, List.cons.injEq]
          simpa using hproject
        · simp only [observedEnd]
          exact hend
  · rintro ⟨run, hruns, hproject, hend⟩
    induction hruns generalizing t w t' with
    | nil c =>
        simp only [projectAbsoluteFrom, observedEnd] at hproject hend
        subst w
        subst t'
        exact LHAObservedRuns.nil c t
    | cons hstep hruns ih =>
        rename_i c c₁ c₂ s run
        cases hlabel : (A.edge s.edge).label with
        | none =>
            simp only [projectAbsoluteFrom, hlabel, observedEnd] at hproject hend
            exact LHAObservedRuns.silent s hstep hlabel
              (ih hproject hend)
        | some a =>
            simp only [projectAbsoluteFrom, hlabel, observedEnd] at hproject hend
            rw [← hproject]
            exact LHAObservedRuns.visible s hstep hlabel
              (ih rfl hend)

def shapeOfSegments (pre suffix : List (LHASegment Var EdgeId)) :
    LHAEdgePair EdgeId :=
  (pre.map LHASegment.edge, suffix.map LHASegment.edge)

def segmentIncrement (s : LHASegment Var EdgeId) (x : Var) : ℝ :=
  s.slope x * s.duration

def prefixSegmentAt (pre : List (LHASegment Var EdgeId))
    (i : Fin (pre.map LHASegment.edge).length) : LHASegment Var EdgeId :=
  pre.get (Fin.cast (by simp) i)

def suffixSegmentAt (suffix : List (LHASegment Var EdgeId))
    (i : Fin (suffix.map LHASegment.edge).length) : LHASegment Var EdgeId :=
  suffix.get (Fin.cast (by simp) i)

def witnessFromSegments [Fintype Var] (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId)) :
    Fin (LHAWitnessDimension (Var := Var) m (shapeOfSegments pre suffix)) → ℝ :=
  fun k =>
    match (lhaWitnessEquiv m (shapeOfSegments pre suffix)).symm k with
    | .inl i => p i
    | .inr (.inl (.inl i)) => (prefixSegmentAt pre i).duration
    | .inr (.inl (.inr i)) => (suffixSegmentAt suffix i).duration
    | .inr (.inr (.inl i, x)) => segmentIncrement (prefixSegmentAt pre i) x
    | .inr (.inr (.inr i, x)) => segmentIncrement (suffixSegmentAt suffix i) x

@[simp] theorem witnessFromSegments_parameter [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ) (pre suffix : List (LHASegment Var EdgeId))
    (i : Fin m) :
    (lhaParameterForm (Var := Var) m (shapeOfSegments pre suffix) i).eval
        (witnessFromSegments m p pre suffix) = p i := by
  simp [lhaParameterForm, witnessFromSegments]

@[simp] theorem witnessFromSegments_prefix_duration [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ) (pre suffix : List (LHASegment Var EdgeId))
    (i : Fin (pre.map LHASegment.edge).length) :
    (lhaDurationForm (Var := Var) m (shapeOfSegments pre suffix) (.inl i)).eval
        (witnessFromSegments m p pre suffix) = (prefixSegmentAt pre i).duration := by
  simp [lhaDurationForm, witnessFromSegments]

@[simp] theorem witnessFromSegments_suffix_duration [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ) (pre suffix : List (LHASegment Var EdgeId))
    (i : Fin (suffix.map LHASegment.edge).length) :
    (lhaDurationForm (Var := Var) m (shapeOfSegments pre suffix) (.inr i)).eval
        (witnessFromSegments m p pre suffix) = (suffixSegmentAt suffix i).duration := by
  simp [lhaDurationForm, witnessFromSegments]

@[simp] theorem witnessFromSegments_prefix_increment [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ) (pre suffix : List (LHASegment Var EdgeId))
    (i : Fin (pre.map LHASegment.edge).length) (x : Var) :
    (lhaIncrementForm m (shapeOfSegments pre suffix) (.inl i) x).eval
        (witnessFromSegments m p pre suffix) =
      segmentIncrement (prefixSegmentAt pre i) x := by
  simp [lhaIncrementForm, witnessFromSegments]

@[simp] theorem witnessFromSegments_suffix_increment [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ) (pre suffix : List (LHASegment Var EdgeId))
    (i : Fin (suffix.map LHASegment.edge).length) (x : Var) :
    (lhaIncrementForm m (shapeOfSegments pre suffix) (.inr i) x).eval
        (witnessFromSegments m p pre suffix) =
      segmentIncrement (suffixSegmentAt suffix i) x := by
  simp [lhaIncrementForm, witnessFromSegments]

def SegmentWitnessMatches [Fintype Var]
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (j : ShapeSegment shape) (segment : LHASegment Var EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) : Prop :=
  (lhaDurationForm m shape j).eval z = segment.duration ∧
  ∀ x, (lhaIncrementForm m shape j x).eval z =
    segmentIncrement segment x

theorem affineStep_of_segment [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m shape) Loc Var)
    (ej : EdgeId × ShapeSegment shape)
    (segment : LHASegment Var EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ)
    (c c' : LHAConfig Loc Var) (t : ℝ)
    (hstate : affineStateConfig st z = c)
    (htime : st.observed.eval z = t)
    (hedge : ej.1 = segment.edge)
    (hwitness : SegmentWitnessMatches m shape ej.2 segment z)
    (hstep : LHASegmentStep A c segment c') :
    AffineRateValid A m shape ej.2 st.location z ∧
    (A.edge ej.1).source = st.location ∧
    (A.edge ej.1).guard.eval
      (evalAffineValuation (affineStepEndpoint m shape ej.2 st) z) ∧
    affineStateConfig (affineStateAfterStep A m shape st ej) z = c' ∧
    (affineStateAfterStep A m shape st ej).observed.eval z =
      t + segmentObservedDuration A segment := by
  rcases hwitness with ⟨hduration, hincrement⟩
  rcases hstep with ⟨⟨hd, hslope, hinvariant⟩, hsource,
    hguard, hlocation, hvaluation, htargetInvariant⟩
  have hloc : st.location = c.location := congrArg LHAConfig.location hstate
  have hval : evalAffineValuation st.valuation z = c.valuation :=
    congrArg LHAConfig.valuation hstate
  have hrate : AffineRateValid A m shape ej.2 st.location z := by
    refine ⟨hduration.symm ▸ hd, ?_⟩
    intro x
    have hs := hslope x
    rw [hloc]
    rw [hduration, hincrement]
    unfold segmentIncrement
    constructor
    · exact mul_le_mul_of_nonneg_right hs.1 hd
    · exact mul_le_mul_of_nonneg_right hs.2 hd
  have hendpoint :
      evalAffineValuation (affineStepEndpoint m shape ej.2 st) z =
        advanceAtSlope c.valuation segment.slope segment.duration := by
    funext x
    rw [affineStepEndpoint_eval]
    simp only [advanceAtSlope]
    rw [hval, hincrement]
    rfl
  have hsource' : (A.edge ej.1).source = st.location := by
    rw [hedge, hloc]
    exact hsource
  have hguard' : (A.edge ej.1).guard.eval
      (evalAffineValuation (affineStepEndpoint m shape ej.2 st) z) := by
    rw [hedge, hendpoint]
    exact hguard
  let st' := affineStateAfterStep A m shape st ej
  have hstate' : affineStateConfig st' z = c' := by
    apply congrArg₂ LHAConfig.mk
    · change (A.edge ej.1).target = c'.location
      rw [hedge]
      exact hlocation.symm
    · change evalAffineValuation
          (affineAssignment (A.edge ej.1).assignment
            (affineStepEndpoint m shape ej.2 st)) z = c'.valuation
      rw [affineAssignment_eval, hedge, hendpoint]
      exact hvaluation.symm
  have htime' : st'.observed.eval z =
      t + segmentObservedDuration A segment := by
    change (affineObservedAfter A m shape ej.2 st).eval z = _
    rw [affineObservedAfter_eval, htime, hduration]
    simp only [segmentObservedDuration]
    have hobs : A.observable st.location =
        A.observable (A.edge segment.edge).source := by
      rw [hsource, ← hloc]
    rw [hobs]
  exact ⟨hrate, hsource', hguard', hstate', htime'⟩

def RunWitnessMatches [Fintype Var]
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (run : List (LHASegment Var EdgeId))
    (steps : List (EdgeId × ShapeSegment shape))
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) : Prop :=
  List.Forall₂ (fun segment ej =>
    ej.1 = segment.edge ∧ SegmentWitnessMatches m shape ej.2 segment z)
    run steps

theorem lhaRuns_to_affineRunValid [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (st : AffineRunState (LHAWitnessDimension (Var := Var) m shape) Loc Var)
    (steps : List (EdgeId × ShapeSegment shape))
    (target : AffineTimedTarget (LHAWitnessDimension (Var := Var) m shape) Label)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ)
    (c c' : LHAConfig Loc Var) (t : ℝ)
    (run : List (LHASegment Var EdgeId))
    (hrun : LHARuns A c run c')
    (hmatches : RunWitnessMatches m shape run steps z)
    (hstate : affineStateConfig st z = c)
    (htime : st.observed.eval z = t)
    (htarget : evalAffineTarget target z = projectAbsoluteFrom A t run) :
    AffineRunValid A m shape st steps target z ∧
    affineStateConfig (affineStateAfterRun A m shape st steps) z = c' ∧
    (affineStateAfterRun A m shape st steps).observed.eval z =
      observedEnd A t run := by
  induction hrun generalizing st steps target t with
  | nil c =>
      cases hmatches
      cases target with
      | nil =>
          simp only [AffineRunValid, affineStateAfterRun, observedEnd]
          exact ⟨trivial, hstate, htime⟩
      | cons bt target =>
          simp [evalAffineTarget, projectAbsoluteFrom] at htarget
  | cons hstep hrun ih =>
      rename_i c c₁ c₂ segment run
      cases hmatches with
      | cons hmatch hmatches =>
          rename_i ej steps
          rcases hmatch with ⟨hedge, hwitness⟩
          obtain ⟨hrate, hsource, hguard, hstate', htime'⟩ :=
            affineStep_of_segment A m shape st ej segment z c c₁ t
              hstate htime hedge hwitness hstep
          let st' := affineStateAfterStep A m shape st ej
          cases hlabel : (A.edge segment.edge).label with
          | none =>
              have hlabel' : (A.edge ej.1).label = none := by
                rw [hedge, hlabel]
              have htargetTail : evalAffineTarget target z =
                  projectAbsoluteFrom A
                    (t + segmentObservedDuration A segment) run := by
                simpa [projectAbsoluteFrom, hlabel] using htarget
              obtain ⟨hvalidTail, hfinal, hend⟩ :=
                ih st' steps target (t + segmentObservedDuration A segment)
                  hmatches hstate' htime' htargetTail
              refine ⟨?_, ?_, ?_⟩
              · simp only [AffineRunValid, hlabel']
                exact ⟨hsource, hrate, hguard, hvalidTail⟩
              · simpa [affineStateAfterRun, st'] using hfinal
              · simpa [affineStateAfterRun, observedEnd, st'] using hend
          | some a =>
              have hlabel' : (A.edge ej.1).label = some a := by
                rw [hedge, hlabel]
              cases target with
              | nil => simp [evalAffineTarget, projectAbsoluteFrom, hlabel] at htarget
              | cons bt target' =>
                  rcases bt with ⟨b, timeForm⟩
                  have hhead :
                      (⟨timeForm.eval z, b⟩ : AbsoluteTimedAction Label) =
                        ⟨t + segmentObservedDuration A segment, a⟩ := by
                    simpa [evalAffineTarget, projectAbsoluteFrom, hlabel]
                      using congrArg List.head? htarget
                  have htail : evalAffineTarget target' z =
                      projectAbsoluteFrom A
                        (t + segmentObservedDuration A segment) run := by
                    simpa [evalAffineTarget, projectAbsoluteFrom, hlabel]
                      using congrArg List.tail htarget
                  have hb : b = a := congrArg AbsoluteTimedAction.label hhead
                  have htf : timeForm.eval z =
                      t + segmentObservedDuration A segment :=
                    congrArg AbsoluteTimedAction.time hhead
                  obtain ⟨hvalidTail, hfinal, hend⟩ :=
                    ih st' steps target'
                      (t + segmentObservedDuration A segment)
                      hmatches hstate' htime' htail
                  refine ⟨?_, ?_, ?_⟩
                  · simp only [AffineRunValid, hlabel']
                    exact ⟨hsource, hrate, hguard, hb.symm,
                      htime'.trans htf.symm, hvalidTail⟩
                  · simpa [affineStateAfterRun, st'] using hfinal
                  · simpa [affineStateAfterRun, observedEnd, st'] using hend

theorem witnessFromSegments_matches_prefix [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId)) :
    RunWitnessMatches m (shapeOfSegments pre suffix) pre
      (keyedPrefix (shapeOfSegments pre suffix))
      (witnessFromSegments m p pre suffix) := by
  unfold RunWitnessMatches
  rw [List.forall₂_iff_get]
  constructor
  · simp [keyedPrefix, shapeOfSegments]
  · intro i hpre hkeys
    let fi : Fin pre.length := ⟨i, hpre⟩
    let mi : Fin (pre.map LHASegment.edge).length :=
      ⟨i, by simpa using hpre⟩
    have hseg : prefixSegmentAt pre mi = pre.get fi := by
      rfl
    have hkey :
        (keyedPrefix (shapeOfSegments pre suffix)).get ⟨i, hkeys⟩ =
          ((pre.get fi).edge, Sum.inl mi) := by
      simp [keyedPrefix, shapeOfSegments, fi, mi]
    rw [hkey]
    refine ⟨rfl, ?_⟩
    constructor
    · change (lhaDurationForm m (shapeOfSegments pre suffix) (.inl mi)).eval
          (witnessFromSegments m p pre suffix) = (pre.get fi).duration
      rw [witnessFromSegments_prefix_duration, hseg]
    · intro x
      change (lhaIncrementForm m (shapeOfSegments pre suffix) (.inl mi) x).eval
          (witnessFromSegments m p pre suffix) =
            segmentIncrement (pre.get fi) x
      rw [witnessFromSegments_prefix_increment, hseg]

theorem witnessFromSegments_matches_suffix [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId)) :
    RunWitnessMatches m (shapeOfSegments pre suffix) suffix
      (keyedSuffix (shapeOfSegments pre suffix))
      (witnessFromSegments m p pre suffix) := by
  unfold RunWitnessMatches
  rw [List.forall₂_iff_get]
  constructor
  · simp [keyedSuffix, shapeOfSegments]
  · intro i hsuffix hkeys
    let fi : Fin suffix.length := ⟨i, hsuffix⟩
    let mi : Fin (suffix.map LHASegment.edge).length :=
      ⟨i, by simpa using hsuffix⟩
    have hseg : suffixSegmentAt suffix mi = suffix.get fi := by
      rfl
    have hkey :
        (keyedSuffix (shapeOfSegments pre suffix)).get ⟨i, hkeys⟩ =
          ((suffix.get fi).edge, Sum.inr mi) := by
      simp [keyedSuffix, shapeOfSegments, fi, mi]
    rw [hkey]
    refine ⟨rfl, ?_⟩
    constructor
    · change (lhaDurationForm m (shapeOfSegments pre suffix) (.inr mi)).eval
          (witnessFromSegments m p pre suffix) = (suffix.get fi).duration
      rw [witnessFromSegments_suffix_duration, hseg]
    · intro x
      change (lhaIncrementForm m (shapeOfSegments pre suffix) (.inr mi) x).eval
          (witnessFromSegments m p pre suffix) =
            segmentIncrement (suffix.get fi) x
      rw [witnessFromSegments_suffix_increment, hseg]

@[simp] theorem lhaParameterMap_witnessFromSegments [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId)) :
    (lhaParameterMap (Var := Var) m (shapeOfSegments pre suffix)).apply
        (witnessFromSegments m p pre suffix) = p := by
  funext i
  simp [lhaParameterMap]

@[simp] theorem liftedPairedEndpointForm_witnessFromSegments [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId))
    (i : Fin (Fintype.card (PairIndex m) + 1)) :
    (liftedPairedEndpointForm (Var := Var) m
      (shapeOfSegments pre suffix) i).eval
        (witnessFromSegments m p pre suffix) =
      pairedScheduleWithEndpoint p i := by
  rw [liftedPairedEndpointForm, RealAffineForm.compMap_eval,
    lhaParameterMap_witnessFromSegments, pairedEndpointAffineForm_eval]

theorem eval_pairedArrivalTarget_witnessFromSegments [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId)) :
    evalAffineTarget (pairedArrivalTarget (Var := Var) m
      (shapeOfSegments pre suffix)) (witnessFromSegments m p pre suffix) =
      absoluteSchedule (pairedScheduleWithEndpoint p)
        Common.Labels.QueueLabel.arrival := by
  simp only [evalAffineTarget, pairedArrivalTarget, absoluteSchedule,
    List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [liftedPairedEndpointForm_witnessFromSegments]

theorem eval_pairedDepartureTarget_witnessFromSegments [Fintype Var]
    (m : ℕ) (p : Fin m → ℝ)
    (pre suffix : List (LHASegment Var EdgeId)) :
    evalAffineTarget (pairedDepartureTarget (Var := Var) m
      (shapeOfSegments pre suffix)) (witnessFromSegments m p pre suffix) =
      absoluteSchedule
        (fun i => pairedScheduleWithEndpoint p i + pairedLatency m)
        Common.Labels.QueueLabel.departure := by
  simp only [evalAffineTarget, pairedDepartureTarget, absoluteSchedule,
    List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [liftedPairedEndpointForm_witnessFromSegments]

theorem initialAffineRunState_eval [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) :
    affineStateConfig (initialAffineRunState A m shape) z =
      ⟨A.initial, lhaZeroValuation⟩ ∧
    (initialAffineRunState A m shape).observed.eval z = 0 := by
  constructor
  · apply congrArg₂ LHAConfig.mk
    · rfl
    · funext x
      simp [initialAffineRunState, evalAffineValuation,
        affineZeroValuation, lhaZeroValuation]
  · simp [initialAffineRunState]

theorem pairedRunValid_of_observedRuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (p : Fin m → ℝ)
    (mid final : LHAConfig Loc Var) (tMid tFinal : ℝ)
    (hprefix : LHAObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0
      (absoluteSchedule (pairedScheduleWithEndpoint p)
        Common.Labels.QueueLabel.arrival) mid tMid)
    (hsuffix : LHAObservedRuns A mid tMid
      (absoluteSchedule
        (fun i => pairedScheduleWithEndpoint p i + pairedLatency m)
        Common.Labels.QueueLabel.departure) final tFinal)
    (haccept : A.accepting final.location) :
    ∃ pre suffix,
      let shape := shapeOfSegments pre suffix
      let z := witnessFromSegments m p pre suffix
      pairedRunValid A m shape z ∧
      affineStateConfig (pairedMidState A m shape) z = mid ∧
      (pairedMidState A m shape).observed.eval z = tMid := by
  obtain ⟨pre, hpreRun, hpreProject, hpreEnd⟩ :=
    (observedRuns_iff_segments A).mp hprefix
  obtain ⟨suffix, hsufRun, hsufProject, hsufEnd⟩ :=
    (observedRuns_iff_segments A).mp hsuffix
  refine ⟨pre, suffix, ?_⟩
  let shape := shapeOfSegments pre suffix
  let z := witnessFromSegments m p pre suffix
  obtain ⟨hinit, hzero⟩ := initialAffineRunState_eval A m shape z
  have harrival : evalAffineTarget
      (pairedArrivalTarget (Var := Var) m shape) z =
      projectAbsoluteFrom A 0 pre := by
    rw [eval_pairedArrivalTarget_witnessFromSegments]
    exact hpreProject.symm
  obtain ⟨hpreValid, hmid, hmidTime⟩ :=
    lhaRuns_to_affineRunValid A m shape
      (initialAffineRunState A m shape) (keyedPrefix shape)
      (pairedArrivalTarget (Var := Var) m shape) z
      ⟨A.initial, lhaZeroValuation⟩ mid 0 pre hpreRun
      (witnessFromSegments_matches_prefix m p pre suffix)
      hinit hzero harrival
  have hmidTime' : (pairedMidState A m shape).observed.eval z = tMid := by
    rw [show pairedMidState A m shape =
      affineStateAfterRun A m shape (initialAffineRunState A m shape)
        (keyedPrefix shape) by rfl]
    rw [hmidTime, hpreEnd]
  have hdeparture : evalAffineTarget
      (pairedDepartureTarget (Var := Var) m shape) z =
      projectAbsoluteFrom A tMid suffix := by
    rw [eval_pairedDepartureTarget_witnessFromSegments]
    exact hsufProject.symm
  obtain ⟨hsufValid, hfinal, hfinalTime⟩ :=
    lhaRuns_to_affineRunValid A m shape
      (pairedMidState A m shape) (keyedSuffix shape)
      (pairedDepartureTarget (Var := Var) m shape) z
      mid final tMid suffix hsufRun
      (witnessFromSegments_matches_suffix m p pre suffix)
      hmid hmidTime' hdeparture
  exact ⟨⟨hpreValid, hsufValid, by
      change A.accepting
        (affineStateAfterRun A m shape (pairedMidState A m shape)
          (keyedSuffix shape)).location
      have hloc := congrArg LHAConfig.location hfinal
      change (affineStateAfterRun A m shape (pairedMidState A m shape)
        (keyedSuffix shape)).location = final.location at hloc
      rw [hloc]
      exact haccept⟩, hmid, hmidTime'⟩

end

end LHA.Core
