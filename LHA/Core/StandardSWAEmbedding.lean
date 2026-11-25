module

public import LHA.Core.PolyhedralInvariants

/-!
# Standard stopwatch automata as real-linear hybrid automata

The real-linear LHA model used by the separation theorem contains ordinary
stopwatch automata.  Stopwatch rates become singleton rate intervals, resets
become diagonal affine assignments, and clock guards retain their standard
meaning.
-/

@[expose] public section

namespace LHA.Core

open LHA.Automata
open LHA.Words

noncomputable section

/-- Conventional stopwatch-automaton location invariants are conjunctions of
atomic clock bounds and diagonal bounds.  Negation remains available in edge
guards, but is not needed as a separate constructor for location invariants. -/
inductive StandardLocationInvariant : ClockConstraint Clock → Prop where
  | top : StandardLocationInvariant .top
  | leConst (x : Clock) (c : ℝ) :
      StandardLocationInvariant (.leConst x c)
  | ltConst (x : Clock) (c : ℝ) :
      StandardLocationInvariant (.ltConst x c)
  | constLe (c : ℝ) (x : Clock) :
      StandardLocationInvariant (.constLe c x)
  | constLt (c : ℝ) (x : Clock) :
      StandardLocationInvariant (.constLt c x)
  | diffLe (x y : Clock) (c : ℝ) :
      StandardLocationInvariant (.diffLe x y c)
  | and {g h : ClockConstraint Clock} :
      StandardLocationInvariant g → StandardLocationInvariant h →
      StandardLocationInvariant (.and g h)

def clockCoordinate [DecidableEq Clock] (x : Clock) : LinearExpression Clock :=
  ⟨fun y => if y = x then 1 else 0⟩

def clockDifference [DecidableEq Clock] (x y : Clock) :
    LinearExpression Clock :=
  ⟨fun z => (if z = x then 1 else 0) - (if z = y then 1 else 0)⟩

@[simp] theorem clockCoordinate_eval [Fintype Clock] [DecidableEq Clock]
    (x : Clock) (v : Clock → ℝ) : (clockCoordinate x).eval v = v x := by
  simp [clockCoordinate, LinearExpression.eval]

@[simp] theorem clockDifference_eval [Fintype Clock] [DecidableEq Clock]
    (x y : Clock) (v : Clock → ℝ) :
    (clockDifference x y).eval v = v x - v y := by
  simp only [clockDifference, LinearExpression.eval]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp

def translateClockConstraint [DecidableEq Clock] :
    ClockConstraint Clock → LinearConstraint Clock
  | .top => .truth
  | .leConst x c => .not (.gt (clockCoordinate x) c)
  | .ltConst x c => .lt (clockCoordinate x) c
  | .constLe c x => .not (.lt (clockCoordinate x) c)
  | .constLt c x => .gt (clockCoordinate x) c
  | .diffLe x y c => .not (.gt (clockDifference x y) c)
  | .not g => .not (translateClockConstraint g)
  | .and g h => .and (translateClockConstraint g) (translateClockConstraint h)

theorem translateClockConstraint_eval [Fintype Clock] [DecidableEq Clock]
    (g : ClockConstraint Clock) (v : Clock → ℝ) :
    (translateClockConstraint g).eval v ↔ g.eval v := by
  induction g <;> simp [translateClockConstraint, LinearConstraint.eval,
    ClockConstraint.eval, *]

theorem translate_standardInvariant_polyhedral [Fintype Clock]
    [DecidableEq Clock] {g : ClockConstraint Clock}
    (hg : StandardLocationInvariant g) :
    PolyhedralConstraint (translateClockConstraint g) := by
  induction hg with
  | top => exact .truth
  | leConst x c => exact .le _ _
  | ltConst x c => exact .lt _ _
  | constLe c x => exact .ge _ _
  | constLt c x => exact .gt _ _
  | diffLe x y c => exact .le _ _
  | and hg hh ihg ihh => exact .and ihg ihh

def resetAssignment [DecidableEq Clock] (resets : Clock → Bool) :
    LinearAssignment Clock where
  matrix := fun x y => if resets x then 0 else if y = x then 1 else 0
  offset := fun _ => 0

@[simp] theorem resetAssignment_apply [Fintype Clock] [DecidableEq Clock]
    (resets : Clock → Bool) (v : Clock → ℝ) :
    (resetAssignment resets).apply v = reset resets v := by
  funext x
  by_cases hreset : resets x
  · simp [resetAssignment, LinearAssignment.apply, reset, hreset]
  · simp [resetAssignment, LinearAssignment.apply, reset, hreset]

def stopwatchRate (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (q : Loc) (x : Clock) : ℝ :=
  if A.rate q x then 1 else 0

def standardSWAtoRealLHA [Fintype Clock]
    [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId) :
    LinearHybridAutomaton Loc Clock Label EdgeId where
  initial := A.initial
  accepting := A.accepting
  observable := fun _ => true
  invariant := fun q => translateClockConstraint (A.invariant q)
  lowerRate := stopwatchRate A
  upperRate := stopwatchRate A
  rateBounds := fun _ _ => le_rfl
  edge := fun e =>
    { source := (A.edge e).source
      guard := translateClockConstraint (A.edge e).guard
      label := some (A.edge e).label
      assignment := resetAssignment (A.edge e).resets
      target := (A.edge e).target }

theorem toRealLinearHybrid_invariantFree [Fintype Clock]
    [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (hfree : ∀ q, A.invariant q = .top) :
    InvariantFree (standardSWAtoRealLHA A) := by
  intro q
  change translateClockConstraint (A.invariant q) = .truth
  rw [hfree]
  rfl

def boolSlope (rate : Clock → Bool) : Clock → ℝ :=
  fun x => if rate x then 1 else 0

@[simp] theorem advance_boolSlope (rate : Clock → Bool)
    (v : Clock → ℝ) (d : ℝ) :
    advanceAtSlope v (boolSlope rate) d = advanceAtRate rate v d := by
  funext x
  simp [advanceAtSlope, advanceAtRate, boolSlope]

def timedConfigToLHA (c : TimedConfig Loc Clock) : LHAConfig Loc Clock :=
  ⟨c.location, c.valuation⟩

def lhaConfigToTimed (c : LHAConfig Loc Clock) : TimedConfig Loc Clock :=
  ⟨c.location, c.valuation⟩

@[simp] theorem timedConfig_roundtrip (c : TimedConfig Loc Clock) :
    lhaConfigToTimed (timedConfigToLHA c) = c := by cases c; rfl

@[simp] theorem lhaConfig_roundtrip (c : LHAConfig Loc Clock) :
    timedConfigToLHA (lhaConfigToTimed c) = c := by cases c; rfl

theorem admissibleSlope_standardSWA [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId) (q : Loc)
    (slope : Clock → ℝ) :
    AdmissibleSlope (standardSWAtoRealLHA A) q slope ↔
      slope = boolSlope (A.rate q) := by
  constructor
  · intro h
    funext x
    exact le_antisymm (h x).2 (h x).1
  · rintro rfl
    intro x
    exact ⟨le_rfl, le_rfl⟩

def segmentOfSWAAction (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (e : EdgeId) (a : TimedAction Label) : LHASegment Clock EdgeId :=
  ⟨a.delay, a.nonnegative, boolSlope (A.rate (A.edge e).source), e⟩

theorem swaStep_to_lhaSegment [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (hstep : SWAStep A c a c') :
    ∃ e,
      LHASegmentStep (standardSWAtoRealLHA A) (timedConfigToLHA c)
        (segmentOfSWAAction A e a) (timedConfigToLHA c') ∧
      (A.edge e).label = a.label := by
  rcases hstep with ⟨e, ⟨hd, hinvariant⟩, hsource, hlabel,
    hguard, htarget, hvaluation, htargetInvariant⟩
  refine ⟨e, ?_, hlabel⟩
  have hadvance : advanceAtSlope c.valuation
      (boolSlope (A.rate (A.edge e).source)) a.delay =
      advanceAtRate (A.rate c.location) c.valuation a.delay := by
    rw [hsource]
    exact advance_boolSlope _ _ _
  refine ⟨⟨hd, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply (admissibleSlope_standardSWA A c.location _).2
    simp [segmentOfSWAAction, hsource]
  · intro u hu0 hud
    change (translateClockConstraint (A.invariant c.location)).eval
      (advanceAtSlope c.valuation
        (boolSlope (A.rate (A.edge e).source)) u)
    rw [translateClockConstraint_eval]
    have hadvanceU : advanceAtSlope c.valuation
        (boolSlope (A.rate (A.edge e).source)) u =
        advanceAtRate (A.rate c.location) c.valuation u := by
      rw [hsource]
      exact advance_boolSlope _ _ _
    rw [hadvanceU]
    exact hinvariant u hu0 (by simpa [segmentOfSWAAction] using hud)
  · change (A.edge e).source = c.location
    exact hsource
  · change (translateClockConstraint (A.edge e).guard).eval
      (advanceAtSlope c.valuation
        (boolSlope (A.rate (A.edge e).source)) a.delay)
    rw [translateClockConstraint_eval, hadvance]
    exact hguard
  · change c'.location = (A.edge e).target
    exact htarget
  · change c'.valuation = (resetAssignment (A.edge e).resets).apply
      (advanceAtSlope c.valuation
        (boolSlope (A.rate (A.edge e).source)) a.delay)
    rw [resetAssignment_apply, hadvance]
    exact hvaluation
  · change (translateClockConstraint (A.invariant c'.location)).eval
      c'.valuation
    rw [translateClockConstraint_eval]
    exact htargetInvariant

theorem lhaSegment_to_swaStep [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (s : LHASegment Clock EdgeId)
    (hstep : LHASegmentStep (standardSWAtoRealLHA A) c s c') :
    SWAStep A (lhaConfigToTimed c)
      ⟨s.duration, s.nonnegative, (A.edge s.edge).label⟩
      (lhaConfigToTimed c') := by
  rcases hstep with ⟨⟨hd, hslope, hinvariant⟩, hsource,
    hguard, htarget, hvaluation, htargetInvariant⟩
  change (A.edge s.edge).source = c.location at hsource
  change (translateClockConstraint (A.edge s.edge).guard).eval
    (advanceAtSlope c.valuation s.slope s.duration) at hguard
  change c'.location = (A.edge s.edge).target at htarget
  change c'.valuation = (resetAssignment (A.edge s.edge).resets).apply
    (advanceAtSlope c.valuation s.slope s.duration) at hvaluation
  change (translateClockConstraint (A.invariant c'.location)).eval
    c'.valuation at htargetInvariant
  have hslopeEq : s.slope = boolSlope (A.rate c.location) :=
    (admissibleSlope_standardSWA A c.location s.slope).1 hslope
  have hadvance : advanceAtSlope c.valuation s.slope s.duration =
      advanceAtRate (A.rate c.location) c.valuation s.duration := by
    rw [hslopeEq]
    exact advance_boolSlope _ _ _
  refine ⟨s.edge, ⟨hd, ?_⟩, hsource, rfl, ?_, htarget, ?_, ?_⟩
  · intro u hu0 hud
    have hi := hinvariant u hu0 hud
    change (translateClockConstraint (A.invariant c.location)).eval
      (advanceAtSlope c.valuation s.slope u) at hi
    rw [translateClockConstraint_eval] at hi
    rw [hslopeEq, advance_boolSlope] at hi
    exact hi
  · rw [translateClockConstraint_eval] at hguard
    rw [hadvance] at hguard
    exact hguard
  · change c'.valuation = reset (A.edge s.edge).resets
      (advanceAtRate (A.rate c.location) c.valuation s.duration)
    change c'.valuation = (resetAssignment (A.edge s.edge).resets).apply
      (advanceAtSlope c.valuation s.slope s.duration) at hvaluation
    rw [resetAssignment_apply, hadvance] at hvaluation
    exact hvaluation
  · rw [translateClockConstraint_eval] at htargetInvariant
    exact htargetInvariant

def absoluteOfTimedFrom (t : ℝ) : TimedWord Label → AbsoluteTimedWord Label
  | [] => []
  | a :: w => ⟨t + a.delay, a.label⟩ ::
      absoluteOfTimedFrom (t + a.delay) w

def timedWordEnd (t : ℝ) : TimedWord Label → ℝ
  | [] => t
  | a :: w => timedWordEnd (t + a.delay) w

theorem swaRuns_to_lhaObserved [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (hrun : SWARuns A c w c') (t : ℝ) :
    LHAObservedRuns (standardSWAtoRealLHA A) (timedConfigToLHA c) t
      (absoluteOfTimedFrom t w) (timedConfigToLHA c')
      (timedWordEnd t w) := by
  induction hrun generalizing t with
  | nil c => exact LHAObservedRuns.nil _ _
  | cons hstep hrun ih =>
      rename_i c c₁ c₂ a w
      obtain ⟨e, hsegment, hlabel⟩ := swaStep_to_lhaSegment A hstep
      let segment := segmentOfSWAAction A e a
      have hrec := ih (t + a.delay)
      have hedgeLabel :
          ((standardSWAtoRealLHA A).edge segment.edge).label = some a.label := by
        change some (A.edge e).label = some a.label
        rw [hlabel]
      have hvis := LHAObservedRuns.visible segment hsegment hedgeLabel hrec
      simpa [absoluteOfTimedFrom, timedWordEnd, segmentObservedDuration,
        standardSWAtoRealLHA, segmentOfSWAAction, segment] using hvis

theorem lhaObserved_to_swaRuns [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (hrun : LHAObservedRuns (standardSWAtoRealLHA A) c t w c' t') :
    ∃ timed,
      SWARuns A (lhaConfigToTimed c) timed (lhaConfigToTimed c') ∧
      absoluteOfTimedFrom t timed = w ∧ timedWordEnd t timed = t' := by
  induction hrun with
  | nil c t => exact ⟨[], SWARuns.nil _, rfl, rfl⟩
  | silent segment hstep hlabel hrun ih =>
      change some (A.edge segment.edge).label = none at hlabel
      simp at hlabel
  | visible segment hstep hlabel hrun ih =>
      rename_i c c₁ c₂ t t' w a
      change some (A.edge segment.edge).label = some a at hlabel
      have hedge : (A.edge segment.edge).label = a := Option.some.inj hlabel
      obtain ⟨timed, htimedRun, habsolute, hend⟩ := ih
      let action : TimedAction Label :=
        ⟨segment.duration, segment.nonnegative, a⟩
      have hfirst := lhaSegment_to_swaStep A segment hstep
      have hfirst' : SWAStep A (lhaConfigToTimed c) action
          (lhaConfigToTimed c₁) := by
        simpa [action, hedge] using hfirst
      refine ⟨action :: timed, SWARuns.cons hfirst' htimedRun, ?_, ?_⟩
      · simp only [absoluteOfTimedFrom]
        have hobs : segmentObservedDuration (standardSWAtoRealLHA A) segment =
            segment.duration := by
          simp [segmentObservedDuration, standardSWAtoRealLHA]
        rw [hobs] at habsolute
        simp [action, hobs, habsolute]
      · simp only [timedWordEnd]
        simpa [action, segmentObservedDuration, standardSWAtoRealLHA] using hend

def SWAAcceptsObserved [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ timed, absoluteOfTimedFrom 0 timed = w ∧ SWAAccepts A timed

theorem swaAcceptsObserved_iff_lha [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock Label EdgeId)
    (w : AbsoluteTimedWord Label) :
    SWAAcceptsObserved A w ↔ LHAAcceptsObserved (standardSWAtoRealLHA A) w := by
  constructor
  · rintro ⟨timed, habsolute, final, hrun, haccept⟩
    have hobs := swaRuns_to_lhaObserved A hrun 0
    rw [habsolute] at hobs
    exact ⟨timedConfigToLHA final, timedWordEnd 0 timed, hobs, haccept⟩
  · rintro ⟨final, tFinal, hrun, haccept⟩
    obtain ⟨timed, htimed, habsolute, hend⟩ :=
      lhaObserved_to_swaRuns A hrun
    refine ⟨timed, habsolute, lhaConfigToTimed final, ?_, haccept⟩
    change SWARuns A ⟨A.initial, zeroValuation⟩ timed
      (lhaConfigToTimed final) at htimed
    exact htimed

def SWADefinesStrictScheduleMaxLat [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock
      Common.Labels.QueueLabel EdgeId) (δ : ℝ) : Prop :=
  ∀ n (arr dep : Fin n → ℝ),
    StrictSchedule arr → StrictSchedule dep →
    (∀ i, 0 ≤ arr i) → (∀ i, 0 ≤ dep i) →
    (∀ i j, arr i < dep j) →
    (SWAAcceptsObserved A (absoluteQueueWord arr dep) ↔
      Common.Queue.MaxLat (scheduleTrace arr dep) δ)

theorem swaDefines_iff_lhaDefines [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock
      Common.Labels.QueueLabel EdgeId) (δ : ℝ) :
    SWADefinesStrictScheduleMaxLat A δ ↔
      DefinesStrictScheduleMaxLat (standardSWAtoRealLHA A) δ := by
  constructor <;> intro h n arr dep harr hdep harr0 hdep0 hcross
  · rw [← swaAcceptsObserved_iff_lha]
    exact h n arr dep harr hdep harr0 hdep0 hcross
  · rw [swaAcceptsObserved_iff_lha]
    exact h n arr dep harr hdep harr0 hdep0 hcross

def SWADefinesParametricStrictMaxLat [Fintype Clock] [DecidableEq Clock]
    (A : StopwatchAutomaton Loc Clock
      Common.Labels.QueueLabel EdgeId) : Prop :=
  ∀ δ, 0 ≤ δ → SWADefinesStrictScheduleMaxLat A δ

theorem invariantFreeStandardSWA_not_defines_parametricMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : ∀ q, A.invariant q = .top) :
    ¬ SWADefinesParametricStrictMaxLat A := by
  intro hall
  have hLHAfree := toRealLinearHybrid_invariantFree A hfree
  apply invariantFreeLHA_not_defines_parametricMaxLat
    (standardSWAtoRealLHA A) hLHAfree
  intro δ hδ
  exact (swaDefines_iff_lhaDefines A δ).mp (hall δ hδ)

theorem invariantFreeStandardSWA_not_defines_fixedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hfree : ∀ q, A.invariant q = .top)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ SWADefinesStrictScheduleMaxLat A δ := by
  intro hdefines
  exact invariantFreeLHA_not_defines_fixedMaxLat
    (standardSWAtoRealLHA A)
    (toRealLinearHybrid_invariantFree A hfree) δ hδ
    ((swaDefines_iff_lhaDefines A δ).mp hdefines)

theorem standardSWA_not_defines_fixedMaxLat {d : ℕ}
    [Countable EdgeId]
    (A : StopwatchAutomaton Loc (Fin d)
      Common.Labels.QueueLabel EdgeId)
    (hinvariant : ∀ q, StandardLocationInvariant (A.invariant q))
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ SWADefinesStrictScheduleMaxLat A δ := by
  intro hdefines
  have hpoly : ∀ q,
      PolyhedralConstraint ((standardSWAtoRealLHA A).invariant q) := by
    intro q
    exact translate_standardInvariant_polyhedral (hinvariant q)
  exact polyhedralLHA_not_defines_fixedMaxLat
    (standardSWAtoRealLHA A) hpoly δ hδ
    ((swaDefines_iff_lhaDefines A δ).mp hdefines)

end

end LHA.Core
