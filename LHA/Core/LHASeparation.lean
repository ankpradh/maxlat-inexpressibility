module

public import LHA.Core.ActualRunExtraction

/-!
# Strict maximum-latency separation for linear hybrid automata

The countably many finite edge-sequence shapes of an invariant-free LHA give
countably many finite affine relations.  A shape has only the automaton's
continuous variables and the observed time at the prefix boundary.  The
paired arrival family has two more real parameters than that boundary state,
so the countable-cell obstruction applies.
-/

@[expose] public section

namespace LHA.Core

open LHA.Words

noncomputable section

def pairedInputParameters [Fintype Var]
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) : Fin m → ℝ :=
  (lhaParameterMap (Var := Var) m shape).apply z

@[simp] theorem pairedInputParameters_apply [Fintype Var]
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) (i : Fin m) :
    pairedInputParameters m shape z i =
      (lhaParameterForm (Var := Var) m shape i).eval z := by
  rfl

theorem eval_pairedArrivalTarget [Fintype Var]
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) :
    evalAffineTarget (pairedArrivalTarget (Var := Var) m shape) z =
      absoluteSchedule
        (pairedScheduleWithEndpoint (pairedInputParameters m shape z))
        Common.Labels.QueueLabel.arrival := by
  simp only [evalAffineTarget, pairedArrivalTarget, absoluteSchedule,
    List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [pairedInputParameters, liftedPairedEndpointForm,
    RealAffineForm.compMap_eval, pairedEndpointAffineForm_eval]

theorem eval_pairedDepartureTarget [Fintype Var]
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) :
    evalAffineTarget (pairedDepartureTarget (Var := Var) m shape) z =
      absoluteSchedule
        (fun i => pairedScheduleWithEndpoint (pairedInputParameters m shape z) i +
          pairedLatency m)
        Common.Labels.QueueLabel.departure := by
  simp only [evalAffineTarget, pairedDepartureTarget, absoluteSchedule,
    List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [pairedInputParameters, liftedPairedEndpointForm,
    RealAffineForm.compMap_eval, pairedEndpointAffineForm_eval]

def pairedBoundaryConfig [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) :
    ObservedConfig Loc Var :=
  (affineStateConfig (pairedMidState A m shape) z,
    (pairedMidState A m shape).observed.eval z)

def pairedCubeValid [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ) : Prop :=
  pairedRunValid A m shape z ∧
    OpenParameterCube (pairedInputParameters m shape z)

def pairedCubeAtoms [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId) :
    List (RealAffineForm (LHAWitnessDimension (Var := Var) m shape)) :=
  pairedRunAtoms A m shape ++
    (List.ofFn fun i : Fin m =>
      (lhaParameterForm (Var := Var) m shape i).add
        (RealAffineForm.const _ 1)) ++
    (List.ofFn fun i : Fin m =>
      (RealAffineForm.const _ 1).sub
        (lhaParameterForm (Var := Var) m shape i))

theorem pairedCubeValid_signInvariant [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId) :
    SignInvariant (fun i : Fin (pairedCubeAtoms A m shape).length =>
      (pairedCubeAtoms A m shape).get i) (pairedCubeValid A m shape) := by
  intro x y hsign
  have hlist : SameSignsOnList (pairedCubeAtoms A m shape) x y := by
    intro f hf s
    obtain ⟨i, hi⟩ := List.get_of_mem hf
    subst f
    exact hsign i s
  have hrunSigns : SameSignsOnList (pairedRunAtoms A m shape) x y :=
    sameSignsOnList_mono (by simp [pairedCubeAtoms]) hlist
  have hrun : pairedRunValid A m shape x ↔ pairedRunValid A m shape y := by
    apply pairedRunValid_signInvariant A m shape
    intro i s
    exact hrunSigns _ (List.get_mem _ _) s
  have hcube : OpenParameterCube (pairedInputParameters m shape x) ↔
      OpenParameterCube (pairedInputParameters m shape y) := by
    constructor
    · intro hx i
      rcases hx i with ⟨hlow, hupp⟩
      rw [pairedInputParameters_apply] at hlow hupp
      let low := (lhaParameterForm (Var := Var) m shape i).add
        (RealAffineForm.const _ 1)
      let high := (RealAffineForm.const _ 1).sub
        (lhaParameterForm (Var := Var) m shape i)
      have hlowSigns : ∀ s, HasAffineSign low s x ↔ HasAffineSign low s y := by
        intro s
        apply hlist
        simp [pairedCubeAtoms, low]
      have hhighSigns : ∀ s, HasAffineSign high s x ↔ HasAffineSign high s y := by
        intro s
        apply hlist
        simp [pairedCubeAtoms, high]
      have hlow' := (sameSigns_preserves_pos hlowSigns).mp
        (show 0 < low.eval x by
          simp [low]
          linarith)
      have hhigh' := (sameSigns_preserves_pos hhighSigns).mp
        (show 0 < high.eval x by
          simp [high]
          linarith)
      simp [low, high] at hlow' hhigh'
      constructor
      · rw [pairedInputParameters_apply]
        linarith
      · rw [pairedInputParameters_apply]
        linarith
    · intro hy i
      rcases hy i with ⟨hlow, hupp⟩
      rw [pairedInputParameters_apply] at hlow hupp
      let low := (lhaParameterForm (Var := Var) m shape i).add
        (RealAffineForm.const _ 1)
      let high := (RealAffineForm.const _ 1).sub
        (lhaParameterForm (Var := Var) m shape i)
      have hlowSigns : ∀ s, HasAffineSign low s x ↔ HasAffineSign low s y := by
        intro s
        apply hlist
        simp [pairedCubeAtoms, low]
      have hhighSigns : ∀ s, HasAffineSign high s x ↔ HasAffineSign high s y := by
        intro s
        apply hlist
        simp [pairedCubeAtoms, high]
      have hlow' := (sameSigns_preserves_pos hlowSigns).mpr
        (show 0 < low.eval y by
          simp [low]
          linarith)
      have hhigh' := (sameSigns_preserves_pos hhighSigns).mpr
        (show 0 < high.eval y by
          simp [high]
          linarith)
      simp [low, high] at hlow' hhigh'
      constructor
      · rw [pairedInputParameters_apply]
        linarith
      · rw [pairedInputParameters_apply]
        linarith
  exact and_congr hrun hcube

def pairedCubeRelation {d : ℕ}
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId) :
    FiniteAffineRunRelation m (d + 1) where
  witnessDimension := LHAWitnessDimension (Var := Fin d) m shape
  atomCount := (pairedCubeAtoms A m shape).length
  atom := fun i => (pairedCubeAtoms A m shape).get i
  valid := pairedCubeValid A m shape
  valid_signInvariant := pairedCubeValid_signInvariant A m shape
  input := lhaParameterMap m shape
  config := affineFormsToMap (pairedConfigForms A m shape)

theorem pairedBoundaryConfig_eq_of_config_eq {d : ℕ}
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (shape : LHAEdgePair EdgeId)
    (x y : Fin (LHAWitnessDimension (Var := Fin d) m shape) → ℝ)
    (hconfig :
      (affineFormsToMap (pairedConfigForms A m shape)).apply x =
        (affineFormsToMap (pairedConfigForms A m shape)).apply y) :
    pairedBoundaryConfig A m shape x = pairedBoundaryConfig A m shape y := by
  have hvaluation :
      evalAffineValuation (pairedMidState A m shape).valuation x =
        evalAffineValuation (pairedMidState A m shape).valuation y := by
    funext i
    have hi := congrFun hconfig (Fin.castSucc i)
    simp [pairedConfigForms] at hi
    exact hi
  have hobserved : (pairedMidState A m shape).observed.eval x =
      (pairedMidState A m shape).observed.eval y := by
    have hi := congrFun hconfig (Fin.last d)
    simp [pairedConfigForms] at hi
    exact hi
  apply Prod.ext
  · apply congrArg₂ LHAConfig.mk
    · rfl
    · exact hvaluation
  · exact hobserved

theorem pairedCubeValid_useful [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (hfree : InvariantFree A)
    (m : ℕ) (hdefines : DefinesStrictScheduleMaxLat A (pairedLatency m))
    (shape : LHAEdgePair EdgeId)
    (z : Fin (LHAWitnessDimension (Var := Var) m shape) → ℝ)
    (hvalid : pairedCubeValid A m shape z) :
    pairedBoundaryConfig A m shape z ∈
      UsefulConfigurations (lhaContinuationRecognizer A m hdefines)
        (pairedPrefix (pairedInputParameters m shape z) hvalid.2) := by
  rcases hvalid.1 with ⟨hprefixValid, hsuffixValid, haccept⟩
  let p := pairedInputParameters m shape z
  obtain ⟨hinit, hzero⟩ := initialAffineRunState_eval A m shape z
  have hprefix := affineRunValid_to_observedRuns A hfree m shape
    (initialAffineRunState A m shape) (keyedPrefix shape)
    (pairedArrivalTarget (Var := Var) m shape) z hprefixValid
  have hsuffix := affineRunValid_to_observedRuns A hfree m shape
    (pairedMidState A m shape) (keyedSuffix shape)
    (pairedDepartureTarget (Var := Var) m shape) z hsuffixValid
  have hprefix' :
      LHAObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0
        (absoluteSchedule (pairedScheduleWithEndpoint p)
          Common.Labels.QueueLabel.arrival)
        (affineStateConfig (pairedMidState A m shape) z)
        ((pairedMidState A m shape).observed.eval z) := by
    rw [eval_pairedArrivalTarget] at hprefix
    simpa [p, hinit, hzero, pairedMidState] using hprefix
  have hsuffix' :
      LHAObservedRuns A
        (affineStateConfig (pairedMidState A m shape) z)
        ((pairedMidState A m shape).observed.eval z)
        (absoluteSchedule
          (fun i => pairedScheduleWithEndpoint p i + pairedLatency m)
          Common.Labels.QueueLabel.departure)
        (affineStateConfig (pairedFinalState A m shape) z)
        ((pairedFinalState A m shape).observed.eval z) := by
    rw [eval_pairedDepartureTarget] at hsuffix
    simpa [p, pairedFinalState] using hsuffix
  constructor
  · simpa [lhaContinuationRecognizer, pairedBoundaryConfig, pairedPrefix,
      p] using hprefix'
  · refine ⟨affineStateConfig (pairedFinalState A m shape) z,
    (pairedFinalState A m shape).observed.eval z, ?_, ?_⟩
    · change LHAObservedRuns A
        (affineStateConfig (pairedMidState A m shape) z)
        ((pairedMidState A m shape).observed.eval z)
        (absoluteSchedule
          (fun i => pairedScheduleWithEndpoint p i + pairedLatency m)
          Common.Labels.QueueLabel.departure)
        (affineStateConfig (pairedFinalState A m shape) z)
        ((pairedFinalState A m shape).observed.eval z)
      exact hsuffix'
    · exact haccept

theorem pairedCubeRelation_unique {d : ℕ}
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : InvariantFree A)
    (m : ℕ) (hdefines : DefinesStrictScheduleMaxLat A (pairedLatency m))
    (shape : LHAEdgePair EdgeId)
    ⦃x y : Fin (LHAWitnessDimension (Var := Fin d) m shape) → ℝ⦄
    (hx : (pairedCubeRelation A m shape).valid x)
    (hy : (pairedCubeRelation A m shape).valid y)
    (hconfig : (pairedCubeRelation A m shape).config.apply x =
      (pairedCubeRelation A m shape).config.apply y) :
    (pairedCubeRelation A m shape).input.apply x =
      (pairedCubeRelation A m shape).input.apply y := by
  let p := pairedInputParameters m shape x
  let q := pairedInputParameters m shape y
  have hpx : OpenParameterCube p := hx.2
  have hqy : OpenParameterCube q := hy.2
  have hxUseful := pairedCubeValid_useful A hfree m hdefines shape x hx
  have hyUseful := pairedCubeValid_useful A hfree m hdefines shape y hy
  have hxUseful' : pairedBoundaryConfig A m shape x ∈
      UsefulConfigurations (lhaContinuationRecognizer A m hdefines)
        (pairedPrefix p hpx) := by
    simpa [p] using hxUseful
  have hyUseful' : pairedBoundaryConfig A m shape y ∈
      UsefulConfigurations (lhaContinuationRecognizer A m hdefines)
        (pairedPrefix q hqy) := by
    simpa [q] using hyUseful
  have hboundary : pairedBoundaryConfig A m shape x =
      pairedBoundaryConfig A m shape y :=
    pairedBoundaryConfig_eq_of_config_eq A m shape x y hconfig
  have hpq : p = q := by
    by_contra hne
    have hcross : Crossing (pairedPrefix p hpx).times
        (pairedPrefix q hqy).times :=
      pairedPrefix_crossing hpx hqy hne
    have hdisjoint := usefulConfigurations_pairwise_disjoint
      (lhaContinuationRecognizer A m hdefines) hcross
    have hyAtX : pairedBoundaryConfig A m shape x ∈
        UsefulConfigurations (lhaContinuationRecognizer A m hdefines)
          (pairedPrefix q hqy) := by
      rw [hboundary]
      exact hyUseful'
    exact Set.disjoint_left.mp hdisjoint hxUseful' hyAtX
  exact hpq

def openParameterSet (m : ℕ) : Set (Fin m → ℝ) :=
  {p | OpenParameterCube p}

theorem openParameterSet_isOpen (m : ℕ) : IsOpen (openParameterSet m) := by
  rw [show openParameterSet m = ⋂ i : Fin m,
      {p : Fin m → ℝ | -1 < p i ∧ p i < 1} by
    ext p
    simp [openParameterSet, OpenParameterCube]]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

theorem openParameterSet_nonempty (m : ℕ) :
    (openParameterSet m).Nonempty := by
  refine ⟨0, ?_⟩
  intro i
  norm_num [openParameterSet, OpenParameterCube]

theorem pairedCubeRelation_cover {d : ℕ}
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (m : ℕ) (hdefines : DefinesStrictScheduleMaxLat A (pairedLatency m)) :
    ∀ p ∈ openParameterSet m, ∃ shape z,
      (pairedCubeRelation A m shape).valid z ∧
      (pairedCubeRelation A m shape).input.apply z = p := by
  intro p hp
  have hpCube : OpenParameterCube p := hp
  let R := lhaContinuationRecognizer A m hdefines
  obtain ⟨ct, hreach, haccept⟩ :=
    usefulConfigurations_nonempty R (pairedPrefix p hpCube)
  rcases haccept with ⟨final, tFinal, hsuffix, hfinalAccepting⟩
  obtain ⟨pre, suffix, hrunValid, hmid, hmidTime⟩ :=
    pairedRunValid_of_observedRuns A m p ct.1 final ct.2 tFinal
      hreach hsuffix hfinalAccepting
  let shape := shapeOfSegments pre suffix
  let z := witnessFromSegments m p pre suffix
  refine ⟨shape, z, ?_, ?_⟩
  · refine ⟨hrunValid, ?_⟩
    simpa [pairedInputParameters, shape, z] using hpCube
  · exact lhaParameterMap_witnessFromSegments m p pre suffix

theorem invariantFreeLHA_not_defines_pairedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : InvariantFree A) :
    ¬ DefinesStrictScheduleMaxLat A (pairedLatency (d + 2)) := by
  intro hdefines
  let m := d + 2
  apply no_countable_finiteAffineRunRelation
    (I := LHAEdgePair EdgeId) (m := m) (d := d + 1)
    (by omega) (openParameterSet_isOpen m) (openParameterSet_nonempty m)
    (pairedCubeRelation A m)
  · intro shape x y hx hy hconfig
    exact pairedCubeRelation_unique A hfree m hdefines shape hx hy hconfig
  · exact pairedCubeRelation_cover A m hdefines

def DefinesParametricStrictScheduleMaxLat [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId) : Prop :=
  ∀ δ, 0 ≤ δ → DefinesStrictScheduleMaxLat A δ

theorem invariantFreeLHA_fails_some_positive_latency {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : InvariantFree A) :
    ∃ δ, 0 < δ ∧ ¬ DefinesStrictScheduleMaxLat A δ := by
  refine ⟨pairedLatency (d + 2), ?_,
    invariantFreeLHA_not_defines_pairedMaxLat A hfree⟩
  dsimp [pairedLatency, pairedEndTime]
  positivity

theorem invariantFreeLHA_not_defines_parametricMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : InvariantFree A) :
    ¬ DefinesParametricStrictScheduleMaxLat A := by
  intro hall
  exact invariantFreeLHA_not_defines_pairedMaxLat A hfree
    (hall (pairedLatency (d + 2)) (pairedLatency_nonnegative _))

end

end LHA.Core
