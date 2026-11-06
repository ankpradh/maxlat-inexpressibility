import LHA.General.NormalizationGuards

/-!
# Full finite-run semantics of the Cassez--Larsen model

Continuous and discrete transitions are separate, as in Definition 2 of
Cassez and Larsen. In particular, successive continuous transitions are
permitted without an intervening discrete edge. A continuous transition
checks the invariant throughout its duration; a discrete transition checks
its guard and the target invariant. Unobservable delays change continuous
values without advancing observed time.
-/

namespace LHA.General

open LHA.Core
open LHA.Automata

noncomputable section

def CLDiscrete [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (e : EdgeId) (c c' : LHAConfig Loc Var) : Prop :=
  (A.edge e).source = c.location ∧
  (A.edge e).guard.eval c.valuation ∧
  c'.location = (A.edge e).target ∧
  c'.valuation = (A.edge e).assignment.apply c.valuation ∧
  (A.invariant c'.location).eval c'.valuation

def observedDelay [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (q : Loc) (duration : ℝ) : ℝ :=
  if A.observable q then duration else 0

inductive CLObservedRuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) :
    LHAConfig Loc Var → ℝ → AbsoluteTimedWord Label →
      LHAConfig Loc Var → ℝ → Prop
  | nil (c) (t) : CLObservedRuns A c t [] c t
  | flow {c c' t t' w} (duration : ℝ) (slope : LHValuation Var) :
      LHAContinuous A c.location c.valuation duration slope →
      CLObservedRuns A
        ⟨c.location, advanceAtSlope c.valuation slope duration⟩
        (t + observedDelay A c.location duration) w c' t' →
      CLObservedRuns A c t w c' t'
  | silent {c c₁ c₂ t t' w} (e : EdgeId) :
      CLDiscrete A e c c₁ → (A.edge e).label = none →
      CLObservedRuns A c₁ t w c₂ t' → CLObservedRuns A c t w c₂ t'
  | visible {c c₁ c₂ t t' w a} (e : EdgeId) :
      CLDiscrete A e c c₁ → (A.edge e).label = some a →
      CLObservedRuns A c₁ t w c₂ t' →
      CLObservedRuns A c t (⟨t, a⟩ :: w) c₂ t'

theorem CLObservedRuns.trans [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (h₁ : CLObservedRuns A c t w c₁ t₁)
    (h₂ : CLObservedRuns A c₁ t₁ w' c₂ t₂) :
    CLObservedRuns A c t (w ++ w') c₂ t₂ := by
  induction h₁ with
  | nil => exact h₂
  | flow duration slope hc hrun ih => exact .flow duration slope hc (ih h₂)
  | silent e he hl hrun ih => exact .silent e he hl (ih h₂)
  | visible e he hl hrun ih => exact .visible e he hl (ih h₂)

def CLAcceptsObserved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (w : AbsoluteTimedWord Label) : Prop :=
  ∃ c t, CLObservedRuns A ⟨A.initial, lhaZeroValuation⟩ 0 w c t ∧
    A.accepting c.location

theorem segmentStep_has_CLDiscrete [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    {c c' : LHAConfig Loc Var} {s : LHASegment Var EdgeId}
    (h : LHASegmentStep A c s c') :
    CLDiscrete A s.edge
      ⟨c.location, advanceAtSlope c.valuation s.slope s.duration⟩ c' := by
  rcases h with ⟨_, hs, hg, ht, hv, hi⟩
  exact ⟨hs, hg, ht, hv, hi⟩

theorem observedRuns_to_CLObservedRuns [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    (h : LHAObservedRuns A c t w c' t') :
    CLObservedRuns A c t w c' t' := by
  induction h with
  | nil => exact .nil _ _
  | @silent c c₁ c₂ t t' w s hs hl hrun ih =>
      have htime : observedDelay A c.location s.duration =
          segmentObservedDuration A s := by
        have hsource := hs.2.1
        simp only [observedDelay, segmentObservedDuration, hsource]
      apply CLObservedRuns.flow s.duration s.slope hs.1
      rw [htime]
      exact CLObservedRuns.silent s.edge (segmentStep_has_CLDiscrete A hs) hl ih
  | @visible c c₁ c₂ t t' w a s hs hl hrun ih =>
      have htime : observedDelay A c.location s.duration =
          segmentObservedDuration A s := by
        have hsource := hs.2.1
        simp only [observedDelay, segmentObservedDuration, hsource]
      apply CLObservedRuns.flow s.duration s.slope hs.1
      rw [htime]
      exact CLObservedRuns.visible s.edge (segmentStep_has_CLDiscrete A hs) hl ih

theorem acceptsObserved_implies_CLAcceptsObserved [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId)
    {w : AbsoluteTimedWord Label} (h : LHAAcceptsObserved A w) :
    CLAcceptsObserved A w := by
  obtain ⟨c, t, hr, ha⟩ := h
  exact ⟨c, t, observedRuns_to_CLObservedRuns A hr, ha⟩

end

end LHA.General
