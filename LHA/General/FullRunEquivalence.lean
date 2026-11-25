module

public import LHA.General.LanguageEquivalence

/-!
# Full runs and grouped runs for invariant-free automata

Consecutive continuous transitions can be combined because each rate set is
a box. A final continuous transition can be dropped for location-based
acceptance. Thus grouping a delay with its following discrete transition
does not change the observed language of an invariant-free automaton.
-/

@[expose] public section

namespace LHA.General

open LHA.Core

noncomputable section

private theorem merge_flow_step [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (hfree : InvariantFree A)
    {c c' : LHAConfig Loc Var} {duration : ℝ} {slope : LHValuation Var}
    {s : LHASegment Var EdgeId}
    (hc : LHAContinuous A c.location c.valuation duration slope)
    (hs : LHASegmentStep A
      ⟨c.location, advanceAtSlope c.valuation slope duration⟩ s c') :
    ∃ s' : LHASegment Var EdgeId,
      LHASegmentStep A c s' c' ∧ s'.edge = s.edge ∧
      segmentObservedDuration A s' =
        observedDelay A c.location duration + segmentObservedDuration A s := by
  have hD : 0 ≤ duration + s.duration := add_nonneg hc.1 s.nonnegative
  let D := duration + s.duration
  let r : LHValuation Var := fun x =>
    if 0 < D then (slope x * duration + s.slope x * s.duration) / D
    else A.lowerRate c.location x
  have hr : AdmissibleSlope A c.location r := by
    intro x
    have h₁ := hc.2.1 x
    have h₂ := hs.1.2.1 x
    dsimp only at h₂
    dsimp [r]
    split
    · rename_i hp
      constructor
      · apply (le_div_iff₀ hp).mpr
        dsimp [D]
        nlinarith [mul_le_mul_of_nonneg_right h₁.1 hc.1,
          mul_le_mul_of_nonneg_right h₂.1 s.nonnegative]
      · apply (div_le_iff₀ hp).mpr
        dsimp [D]
        nlinarith [mul_le_mul_of_nonneg_right h₁.2 hc.1,
          mul_le_mul_of_nonneg_right h₂.2 s.nonnegative]
    · exact ⟨le_rfl, A.rateBounds c.location x⟩
  have hend : advanceAtSlope c.valuation r D =
      advanceAtSlope (advanceAtSlope c.valuation slope duration)
        s.slope s.duration := by
    funext x
    dsimp [advanceAtSlope, r]
    split
    · rename_i hp
      rw [div_mul_cancel₀ _ (ne_of_gt hp)]
      ring
    · rename_i hp
      have hd : duration = 0 := by dsimp [D] at hp; linarith [hc.1, s.nonnegative]
      have he : s.duration = 0 := by dsimp [D] at hp; linarith [hc.1]
      simp [D, hd, he]
  let s' : LHASegment Var EdgeId := ⟨D, hD, r, s.edge⟩
  refine ⟨s', ?_, rfl, ?_⟩
  · refine ⟨⟨hD, hr, ?_⟩, hs.2.1, ?_, hs.2.2.2.1, ?_, hs.2.2.2.2.2⟩
    · intro u hu huD
      rw [hfree c.location]
      trivial
    · change (A.edge s.edge).guard.eval (advanceAtSlope c.valuation r D)
      rw [hend]
      exact hs.2.2.1
    · change c'.valuation = (A.edge s.edge).assignment.apply
        (advanceAtSlope c.valuation r D)
      rw [hend]
      exact hs.2.2.2.2.1
  · have hsource := hs.2.1
    change (A.edge s.edge).source = c.location at hsource
    simp only [segmentObservedDuration, observedDelay, s', hsource]
    split <;> simp [D]

private theorem prepend_flow_accepting [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (hfree : InvariantFree A)
    {c : LHAConfig Loc Var} {duration : ℝ} {slope : LHValuation Var}
    (hc : LHAContinuous A c.location c.valuation duration slope)
    {t : ℝ} {w : AbsoluteTimedWord Label}
    (h : ∃ c' t', LHAObservedRuns A
      ⟨c.location, advanceAtSlope c.valuation slope duration⟩
      (t + observedDelay A c.location duration) w c' t' ∧
      A.accepting c'.location) :
    ∃ c' t', LHAObservedRuns A c t w c' t' ∧ A.accepting c'.location := by
  obtain ⟨c', t', hr, ha⟩ := h
  cases hr with
  | nil => exact ⟨c, t, .nil _ _, ha⟩
  | silent s hs hl hrun =>
      obtain ⟨s', hs', he, hd⟩ := merge_flow_step A hfree hc hs
      refine ⟨c', t', .silent s' hs' (by simpa [he] using hl) ?_, ha⟩
      simpa only [hd, add_assoc] using hrun
  | visible s hs hl hrun =>
      obtain ⟨s', hs', he, hd⟩ := merge_flow_step A hfree hc hs
      refine ⟨c', t', ?_, ha⟩
      have htime : t + observedDelay A c.location duration +
          segmentObservedDuration A s = t + segmentObservedDuration A s' := by
        rw [hd, add_assoc]
      rw [htime] at hrun
      have hv := LHAObservedRuns.visible s' hs' (by simpa [he] using hl) hrun
      simpa only [hd, add_assoc] using hv

/-- Full finite runs have the same accepted observed words as grouped runs.
Neither terminal valuations nor terminal elapsed times need be preserved. -/
theorem invariantFree_accepts_iff_CLAccepts [Fintype Var]
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (hfree : InvariantFree A)
    (w : AbsoluteTimedWord Label) :
    LHAAcceptsObserved A w ↔ CLAcceptsObserved A w := by
  constructor
  · exact acceptsObserved_implies_CLAcceptsObserved A
  · rintro ⟨c', t', hr, ha⟩
    have hgeneral : ∀ {c t w c' t'}, CLObservedRuns A c t w c' t' →
        A.accepting c'.location →
        ∃ c'' t'', LHAObservedRuns A c t w c'' t'' ∧ A.accepting c''.location := by
      intro c t w c' t' hr
      induction hr with
      | nil c t => intro ha; exact ⟨c, t, .nil _ _, ha⟩
      | flow duration slope hc hrun ih =>
          intro ha
          exact prepend_flow_accepting A hfree hc (ih ha)
      | @silent c c₁ c₂ t t' w e he hl hrun ih =>
          intro ha
          obtain ⟨c'', t'', htail, hat⟩ := ih ha
          let s : LHASegment Var EdgeId :=
            ⟨0, le_rfl, A.lowerRate c.location, e⟩
          have hz : advanceAtSlope c.valuation (A.lowerRate c.location) 0 =
              c.valuation := by funext x; simp [advanceAtSlope]
          have hs : LHASegmentStep A c s c₁ := by
            refine ⟨⟨le_rfl, ?_, ?_⟩, he.1, ?_, he.2.2.1, ?_, he.2.2.2.2⟩
            · intro x; exact ⟨le_rfl, A.rateBounds _ _⟩
            · intro u hu hu0; rw [hfree c.location]; trivial
            · change (A.edge e).guard.eval
                (advanceAtSlope c.valuation (A.lowerRate c.location) 0)
              rw [hz]
              exact he.2.1
            · change c₁.valuation = (A.edge e).assignment.apply
                (advanceAtSlope c.valuation (A.lowerRate c.location) 0)
              rw [hz]
              exact he.2.2.2.1
          refine ⟨c'', t'', .silent s hs hl ?_, hat⟩
          simpa [s, segmentObservedDuration] using htail
      | @visible c c₁ c₂ t t' w a e he hl hrun ih =>
          intro ha
          obtain ⟨c'', t'', htail, hat⟩ := ih ha
          let s : LHASegment Var EdgeId :=
            ⟨0, le_rfl, A.lowerRate c.location, e⟩
          have hz : advanceAtSlope c.valuation (A.lowerRate c.location) 0 =
              c.valuation := by funext x; simp [advanceAtSlope]
          have hs : LHASegmentStep A c s c₁ := by
            refine ⟨⟨le_rfl, ?_, ?_⟩, he.1, ?_, he.2.2.1, ?_, he.2.2.2.2⟩
            · intro x; exact ⟨le_rfl, A.rateBounds _ _⟩
            · intro u hu hu0; rw [hfree c.location]; trivial
            · change (A.edge e).guard.eval
                (advanceAtSlope c.valuation (A.lowerRate c.location) 0)
              rw [hz]
              exact he.2.1
            · change c₁.valuation = (A.edge e).assignment.apply
                (advanceAtSlope c.valuation (A.lowerRate c.location) 0)
              rw [hz]
              exact he.2.2.2.1
          have htime : segmentObservedDuration A s = 0 := by
            simp [s, segmentObservedDuration]
          have htail' : LHAObservedRuns A c₁ (t + segmentObservedDuration A s)
              w c'' t'' := by simpa [htime] using htail
          have hv := LHAObservedRuns.visible s hs hl htail'
          exact ⟨c'', t'', by simpa [htime] using hv, hat⟩
    exact hgeneral hr ha

/-- The invariant-elimination lemma with full run semantics on both sides. -/
theorem normalization_full_language_equivalence
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (w : AbsoluteTimedWord Label) :
    CLAcceptsObserved A w ↔ CLAcceptsObserved (normalizedLHA A) w :=
  (normalization_language_equivalence A w).trans
    (invariantFree_accepts_iff_CLAccepts _ (normalizedLHA_invariant_free A) w)

end
end LHA.General
