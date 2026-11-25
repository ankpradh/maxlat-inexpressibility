module

public import LHA.Core.LHASeparation

/-!
# Time scaling for linear hybrid automata

Multiplying every visible duration by a positive constant and dividing every
derivative by the same constant preserves the continuous state reached by a
run.  This file records that correspondence for both segments and observed
runs.  It is used to turn the variable latency bound in the geometric
separation into any prescribed positive bound.
-/

@[expose] public section

namespace LHA.Core

open Common.Queue
open LHA.Words

noncomputable section

def timeScaledLHA [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c) : LinearHybridAutomaton Loc Var Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := A.observable
  invariant := A.invariant
  lowerRate := fun q x => A.lowerRate q x / c
  upperRate := fun q x => A.upperRate q x / c
  rateBounds := by
    intro q x
    exact (div_le_div_iff_of_pos_right hc).mpr (A.rateBounds q x)
  edge := A.edge

def scaleLHASegment (c : ℝ) (hc : 0 ≤ c)
    (s : LHASegment Var EdgeId) : LHASegment Var EdgeId where
  duration := c * s.duration
  nonnegative := mul_nonneg hc s.nonnegative
  slope := fun x => s.slope x / c
  edge := s.edge

def unscaleLHASegment (c : ℝ) (hc : 0 < c)
    (s : LHASegment Var EdgeId) : LHASegment Var EdgeId where
  duration := s.duration / c
  nonnegative := div_nonneg s.nonnegative hc.le
  slope := fun x => c * s.slope x
  edge := s.edge

@[simp] theorem advance_scaledSlope_scaledDuration
    (v slope : LHValuation Var) (d c : ℝ) (hc : c ≠ 0) :
    advanceAtSlope v (fun x => slope x / c) (c * d) =
      advanceAtSlope v slope d := by
  funext x
  simp only [advanceAtSlope]
  field_simp

@[simp] theorem advance_unscaledSlope_unscaledDuration
    (v slope : LHValuation Var) (d c : ℝ) (hc : c ≠ 0) :
    advanceAtSlope v (fun x => c * slope x) (d / c) =
      advanceAtSlope v slope d := by
  funext x
  simp only [advanceAtSlope]
  field_simp

theorem scaleLHASegment_step [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c)
    (s : LHASegment Var EdgeId) :
    LHASegmentStep A cfg s cfg' →
      LHASegmentStep (timeScaledLHA A c hc) cfg
        (scaleLHASegment c hc.le s) cfg' := by
  rintro ⟨⟨hd, hslope, hinvariant⟩, hsource, hguard,
    htarget, hvaluation, htargetInvariant⟩
  have hc0 : c ≠ 0 := ne_of_gt hc
  refine ⟨⟨mul_nonneg hc.le hd, ?_, ?_⟩,
    hsource, ?_, htarget, ?_, htargetInvariant⟩
  · intro x
    constructor
    · exact (div_le_div_iff_of_pos_right hc).mpr (hslope x).1
    · exact (div_le_div_iff_of_pos_right hc).mpr (hslope x).2
  · intro u hu0 hud
    have huDiv0 : 0 ≤ u / c := div_nonneg hu0 hc.le
    have huDivD : u / c ≤ s.duration := by
      apply (div_le_iff₀ hc).mpr
      change u ≤ c * s.duration at hud
      simpa [mul_comm] using hud
    have hi := hinvariant (u / c) huDiv0 huDivD
    have hadvance :
        advanceAtSlope cfg.valuation (fun x => s.slope x / c) u =
          advanceAtSlope cfg.valuation s.slope (u / c) := by
      funext x
      simp only [advanceAtSlope]
      field_simp
    change (A.invariant cfg.location).eval
      (advanceAtSlope cfg.valuation (fun x => s.slope x / c) u)
    rw [hadvance]
    exact hi
  · change (A.edge s.edge).guard.eval
      (advanceAtSlope cfg.valuation (fun x => s.slope x / c)
        (c * s.duration))
    rw [advance_scaledSlope_scaledDuration _ _ _ _ hc0]
    exact hguard
  · change cfg'.valuation = (A.edge s.edge).assignment.apply
      (advanceAtSlope cfg.valuation (fun x => s.slope x / c)
        (c * s.duration))
    rw [advance_scaledSlope_scaledDuration _ _ _ _ hc0]
    exact hvaluation

theorem unscaleLHASegment_step [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c)
    (s : LHASegment Var EdgeId) :
    LHASegmentStep (timeScaledLHA A c hc) cfg s cfg' →
      LHASegmentStep A cfg (unscaleLHASegment c hc s) cfg' := by
  rintro ⟨⟨hd, hslope, hinvariant⟩, hsource, hguard,
    htarget, hvaluation, htargetInvariant⟩
  have hc0 : c ≠ 0 := ne_of_gt hc
  refine ⟨⟨div_nonneg hd hc.le, ?_, ?_⟩,
    hsource, ?_, htarget, ?_, htargetInvariant⟩
  · intro x
    constructor
    · have h := (hslope x).1
      change A.lowerRate cfg.location x / c ≤ s.slope x at h
      have := (div_le_iff₀ hc).mp h
      change A.lowerRate cfg.location x ≤
        (unscaleLHASegment c hc s).slope x
      simpa [unscaleLHASegment, mul_comm] using this
    · have h := (hslope x).2
      change s.slope x ≤ A.upperRate cfg.location x / c at h
      have := (le_div_iff₀ hc).mp h
      change (unscaleLHASegment c hc s).slope x ≤
        A.upperRate cfg.location x
      simpa [unscaleLHASegment, mul_comm] using this
  · intro u hu0 hud
    have hcu0 : 0 ≤ c * u := mul_nonneg hc.le hu0
    have hcud : c * u ≤ s.duration := by
      change u ≤ s.duration / c at hud
      simpa [mul_comm] using (le_div_iff₀ hc).mp hud
    have hi := hinvariant (c * u) hcu0 hcud
    have hadvance :
        advanceAtSlope cfg.valuation (fun x => c * s.slope x) u =
          advanceAtSlope cfg.valuation s.slope (c * u) := by
      funext x
      simp only [advanceAtSlope]
      ring
    change (A.invariant cfg.location).eval
      (advanceAtSlope cfg.valuation (fun x => c * s.slope x) u)
    rw [hadvance]
    exact hi
  · change (A.edge s.edge).guard.eval
      (advanceAtSlope cfg.valuation (fun x => c * s.slope x)
        (s.duration / c))
    change (A.edge s.edge).guard.eval
      (advanceAtSlope cfg.valuation s.slope s.duration) at hguard
    rw [advance_unscaledSlope_unscaledDuration _ _ _ _ hc0]
    exact hguard
  · change cfg'.valuation = (A.edge s.edge).assignment.apply
      (advanceAtSlope cfg.valuation (fun x => c * s.slope x)
        (s.duration / c))
    change cfg'.valuation = (A.edge s.edge).assignment.apply
      (advanceAtSlope cfg.valuation s.slope s.duration) at hvaluation
    rw [advance_unscaledSlope_unscaledDuration _ _ _ _ hc0]
    exact hvaluation

def scaleAbsoluteWord (c : ℝ) (w : AbsoluteTimedWord Label) :
    AbsoluteTimedWord Label :=
  w.map fun a => ⟨c * a.time, a.label⟩

def unscaleAbsoluteWord (c : ℝ) (w : AbsoluteTimedWord Label) :
    AbsoluteTimedWord Label :=
  w.map fun a => ⟨a.time / c, a.label⟩

@[simp] theorem unscale_scaleAbsoluteWord (c : ℝ) (hc : c ≠ 0)
    (w : AbsoluteTimedWord Label) :
    unscaleAbsoluteWord c (scaleAbsoluteWord c w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp [scaleAbsoluteWord, unscaleAbsoluteWord, List.map_map,
        Function.comp_def, ih, hc]

theorem segmentObservedDuration_scale_pos [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c) (s : LHASegment Var EdgeId) :
    segmentObservedDuration (timeScaledLHA A c hc)
      (scaleLHASegment c hc.le s) = c * segmentObservedDuration A s := by
  simp only [segmentObservedDuration, timeScaledLHA, scaleLHASegment]
  split <;> simp_all

theorem segmentObservedDuration_unscale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c) (s : LHASegment Var EdgeId) :
    segmentObservedDuration A (unscaleLHASegment c hc s) =
      segmentObservedDuration (timeScaledLHA A c hc) s / c := by
  simp only [segmentObservedDuration, timeScaledLHA, unscaleLHASegment]
  by_cases h : A.observable (A.edge s.edge).source = true <;> simp [h]

theorem observedRuns_scale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c)
    (h : LHAObservedRuns A cfg t w cfg' t') :
    LHAObservedRuns (timeScaledLHA A c hc) cfg (c * t)
      (scaleAbsoluteWord c w) cfg' (c * t') := by
  induction h with
  | nil cfg t => exact LHAObservedRuns.nil _ _
  | silent s hstep hlabel hrun ih =>
      rename_i cfg0 cfg1 cfg2 t0 t1 w0
      have hstep' := scaleLHASegment_step A c hc s hstep
      have hobs := segmentObservedDuration_scale_pos A c hc s
      have ih' : LHAObservedRuns (timeScaledLHA A c hc) cfg1
          (c * t0 + segmentObservedDuration
            (timeScaledLHA A c hc) (scaleLHASegment c hc.le s))
          (scaleAbsoluteWord c w0) cfg2 (c * t1) := by
        convert ih using 1 <;> rw [hobs] <;> ring
      have hlabel' : ((timeScaledLHA A c hc).edge
          (scaleLHASegment c hc.le s).edge).label = none := by
        change (A.edge s.edge).label = none
        exact hlabel
      exact LHAObservedRuns.silent (scaleLHASegment c hc.le s)
        hstep' hlabel' ih'
  | visible s hstep hlabel hrun ih =>
      rename_i cfg0 cfg1 cfg2 t0 t1 w0 label
      have hstep' := scaleLHASegment_step A c hc s hstep
      have hobs := segmentObservedDuration_scale_pos A c hc s
      have ih' : LHAObservedRuns (timeScaledLHA A c hc) cfg1
          (c * t0 + segmentObservedDuration
            (timeScaledLHA A c hc) (scaleLHASegment c hc.le s))
          (scaleAbsoluteWord c w0) cfg2 (c * t1) := by
        convert ih using 1 <;> rw [hobs] <;> ring
      have hlabel' : ((timeScaledLHA A c hc).edge
          (scaleLHASegment c hc.le s).edge).label = some label := by
        change (A.edge s.edge).label = some label
        exact hlabel
      have hvis := LHAObservedRuns.visible (scaleLHASegment c hc.le s)
        hstep' hlabel' ih'
      simpa [scaleAbsoluteWord, hobs, mul_add] using hvis

theorem observedRuns_unscale [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c)
    (h : LHAObservedRuns (timeScaledLHA A c hc) cfg t w cfg' t') :
    LHAObservedRuns A cfg (t / c) (unscaleAbsoluteWord c w) cfg' (t' / c) := by
  induction h with
  | nil cfg t => exact LHAObservedRuns.nil _ _
  | silent s hstep hlabel hrun ih =>
      have hstep' := unscaleLHASegment_step A c hc s hstep
      have hobs := segmentObservedDuration_unscale A c hc s
      have ih' := ih
      rw [add_div, ← hobs] at ih'
      exact LHAObservedRuns.silent (unscaleLHASegment c hc s)
        hstep' hlabel ih'
  | visible s hstep hlabel hrun ih =>
      have hstep' := unscaleLHASegment_step A c hc s hstep
      have hobs := segmentObservedDuration_unscale A c hc s
      have ih' := ih
      rw [add_div, ← hobs] at ih'
      have hvis := LHAObservedRuns.visible (unscaleLHASegment c hc s)
        hstep' hlabel ih'
      simpa [unscaleAbsoluteWord, add_div, hobs] using hvis

theorem acceptsObserved_scale_iff [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c) (w : AbsoluteTimedWord Label) :
    LHAAcceptsObserved (timeScaledLHA A c hc) (scaleAbsoluteWord c w) ↔
      LHAAcceptsObserved A w := by
  constructor
  · rintro ⟨final, tFinal, hrun, haccept⟩
    have hrun' := observedRuns_unscale A c hc hrun
    simp [unscale_scaleAbsoluteWord, ne_of_gt hc] at hrun'
    exact ⟨final, tFinal / c, hrun', haccept⟩
  · rintro ⟨final, tFinal, hrun, haccept⟩
    refine ⟨final, c * tFinal, ?_, haccept⟩
    convert observedRuns_scale A c hc hrun using 1 <;>
      simp [timeScaledLHA]

def divideSchedule (c : ℝ) {n : ℕ} (s : Fin n → ℝ) : Fin n → ℝ :=
  fun i => s i / c

theorem divideSchedule_strict {n : ℕ} {s : Fin n → ℝ}
    (c : ℝ) (hc : 0 < c) (hs : StrictSchedule s) :
    StrictSchedule (divideSchedule c s) := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right hc).mpr (hs hij)

theorem divideSchedule_nonnegative {n : ℕ} {s : Fin n → ℝ}
    (c : ℝ) (hc : 0 < c) (hs : ∀ i, 0 ≤ s i) :
    ∀ i, 0 ≤ divideSchedule c s i := by
  intro i
  exact div_nonneg (hs i) hc.le

theorem divideSchedule_cross {n : ℕ} {arr dep : Fin n → ℝ}
    (c : ℝ) (hc : 0 < c) (hcross : ∀ i j, arr i < dep j) :
    ∀ i j, divideSchedule c arr i < divideSchedule c dep j := by
  intro i j
  exact (div_lt_div_iff_of_pos_right hc).mpr (hcross i j)

theorem deadlineBound_divide_iff {n : ℕ} (arr dep : Fin n → ℝ)
    (δ c : ℝ) (hc : 0 < c) :
    DeadlineBound (divideSchedule c arr) (divideSchedule c dep) δ ↔
      DeadlineBound arr dep (c * δ) := by
  constructor
  · intro h i
    have hi := h i
    dsimp [divideSchedule] at hi
    have hi' := (div_le_iff₀ hc).mp hi
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0] at hi'
    nlinarith
  · intro h i
    have hi := h i
    dsimp [divideSchedule]
    apply (div_le_iff₀ hc).mpr
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hc0]
    nlinarith

theorem scaleAbsoluteSchedule_divide {n : ℕ}
    (s : Fin n → ℝ)
    (label : Common.Labels.QueueLabel)
    (c : ℝ) (hc : c ≠ 0) :
    scaleAbsoluteWord c (absoluteSchedule (divideSchedule c s) label) =
      absoluteSchedule s label := by
  simp only [scaleAbsoluteWord, absoluteSchedule, List.map_ofFn,
    divideSchedule]
  apply congrArg List.ofFn
  funext i
  change (⟨c * (s i / c), label⟩ :
      AbsoluteTimedAction Common.Labels.QueueLabel) =
    ⟨s i, label⟩
  rw [mul_div_cancel₀ (s i) hc]

theorem scaleAbsoluteQueueWord_divide {n : ℕ}
    (arr dep : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    scaleAbsoluteWord c
        (absoluteQueueWord (divideSchedule c arr) (divideSchedule c dep)) =
      absoluteQueueWord arr dep := by
  simp only [absoluteQueueWord, scaleAbsoluteWord, List.map_append]
  change scaleAbsoluteWord c
      (absoluteSchedule (divideSchedule c arr)
        Common.Labels.QueueLabel.arrival) ++
    scaleAbsoluteWord c
      (absoluteSchedule (divideSchedule c dep)
        Common.Labels.QueueLabel.departure) = _
  rw [scaleAbsoluteSchedule_divide arr _ c hc,
    scaleAbsoluteSchedule_divide dep _ c hc]

theorem maxLat_divide_iff {n : ℕ} (arr dep : Fin n → ℝ)
    (δ c : ℝ) (hc : 0 < c) (hδ : 0 ≤ δ)
    (harr : StrictSchedule arr) (hdep : StrictSchedule dep)
    (harr0 : ∀ i, 0 ≤ arr i) :
    MaxLat (scheduleTrace (divideSchedule c arr) (divideSchedule c dep)) δ ↔
      MaxLat (scheduleTrace arr dep) (c * δ) := by
  rw [scheduleTrace_maxLat_iff hδ
      (divideSchedule_nonnegative c hc harr0)
      (divideSchedule_strict c hc harr)
      (divideSchedule_strict c hc hdep),
    scheduleTrace_maxLat_iff (mul_nonneg hc.le hδ) harr0 harr hdep]
  exact deadlineBound_divide_iff arr dep δ c hc

theorem timeScaledLHA_defines [Fintype Var]
    (A : LinearHybridAutomaton Loc Var
      Common.Labels.QueueLabel EdgeId)
    (δ c : ℝ) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hdefines : DefinesStrictScheduleMaxLat A δ) :
    DefinesStrictScheduleMaxLat (timeScaledLHA A c hc) (c * δ) := by
  intro n arr dep harr hdep harr0 hdep0 hcross
  have harr' := divideSchedule_strict c hc harr
  have hdep' := divideSchedule_strict c hc hdep
  have harr0' := divideSchedule_nonnegative c hc harr0
  have hdep0' := divideSchedule_nonnegative c hc hdep0
  have hcross' := divideSchedule_cross c hc hcross
  have hlang := hdefines n (divideSchedule c arr) (divideSchedule c dep)
    harr' hdep' harr0' hdep0' hcross'
  have hword := scaleAbsoluteQueueWord_divide arr dep c (ne_of_gt hc)
  have haccept :
      LHAAcceptsObserved (timeScaledLHA A c hc)
          (absoluteQueueWord arr dep) ↔
        LHAAcceptsObserved A
          (absoluteQueueWord (divideSchedule c arr) (divideSchedule c dep)) := by
    rw [← hword]
    exact acceptsObserved_scale_iff A c hc _
  exact haccept.trans (hlang.trans
    (maxLat_divide_iff arr dep δ c hc hδ harr hdep harr0))

theorem timeScaledLHA_invariantFree [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (c : ℝ) (hc : 0 < c) (hfree : InvariantFree A) :
    InvariantFree (timeScaledLHA A c hc) := by
  intro q
  exact hfree q

theorem invariantFreeLHA_not_defines_fixedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : LinearHybridAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : InvariantFree A) (δ : ℝ) (hδ : 0 < δ) :
    ¬ DefinesStrictScheduleMaxLat A δ := by
  intro hdefines
  let m := d + 2
  let target := pairedLatency m
  let c := target / δ
  have htarget : 0 < target := by
    dsimp [target, pairedLatency, pairedEndTime, m]
    positivity
  have hc : 0 < c := div_pos htarget hδ
  have hscaled := timeScaledLHA_defines A δ c hδ.le hc hdefines
  have hbound : c * δ = pairedLatency (d + 2) := by
    dsimp [c, target, m]
    field_simp [ne_of_gt hδ]
  rw [hbound] at hscaled
  exact invariantFreeLHA_not_defines_pairedMaxLat
    (timeScaledLHA A c hc) (timeScaledLHA_invariantFree A c hc hfree) hscaled

end

end LHA.Core
