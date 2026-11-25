module

public import LHA.General.RecoverSteps

/-!
The source semantics permits separate continuous and discrete transitions.
The target semantics groups a delay with its following edge. Both directions
below preserve the complete observed word, including absolute timestamps.
-/

@[expose] public section

namespace LHA.General
open LHA.Core
noncomputable section

theorem recover_runs
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    {c c' : LHAConfig (WorkLoc A) (WorkVar d)} {t t' : ℝ} {w}
    (h : LHAObservedRuns (normalizedLHA A) c t w c' t')
    (ha : (normalizedLHA A).accepting c'.location)
    {o : LHAConfig Loc (Fin d)} (hrep : Represents A c o) :
    ∃ o', Represents A c' o' ∧ CLObservedRuns A o t w o' t' ∧
      A.accepting o'.location := by
  induction h generalizing o with
  | nil c t =>
      cases hrep with
      | boundary q v => exact ⟨⟨q, v⟩, .boundary _ _, .nil _ _, ha⟩
      | flow piece v => exact False.elim ha
  | silent s hs hl hrun ih =>
      obtain ⟨o₁, hr₁, hs₁⟩ := recover_segment A hrep hs _
      obtain ⟨o₂, hr₂, hrun₂, ha₂⟩ := ih ha hr₁
      refine ⟨o₂, hr₂, ?_, ha₂⟩
      have hh := CLObservedRuns.trans A hs₁ hrun₂
      simpa only [stepWord, hl, List.nil_append] using hh
  | visible s hs hl hrun ih =>
      obtain ⟨o₁, hr₁, hs₁⟩ := recover_segment A hrep hs _
      obtain ⟨o₂, hr₂, hrun₂, ha₂⟩ := ih ha hr₁
      refine ⟨o₂, hr₂, ?_, ha₂⟩
      have hh := CLObservedRuns.trans A hs₁ hrun₂
      simpa only [stepWord, hl, List.singleton_append] using hh

theorem normalized_zero_valuation :
    (lhaZeroValuation : LHValuation (WorkVar d)) =
      boundaryValuation (lhaZeroValuation : LHValuation (Fin d)) := by
  funext i
  cases i with
  | none => rfl
  | some bx => rcases bx with ⟨b, x⟩; cases b <;> rfl

theorem normalization_language_equivalence
    (A : LinearHybridAutomaton Loc (Fin d) Label EdgeId)
    (w : AbsoluteTimedWord Label) :
    CLAcceptsObserved A w ↔ LHAAcceptsObserved (normalizedLHA A) w := by
  constructor
  · rintro ⟨c, t, hr, ha⟩
    refine ⟨boundaryConfig A c.location c.valuation, t, ?_, ha⟩
    have hn := normalize_runs A hr
    simpa only [normalizedLHA, boundaryConfig, normalized_zero_valuation] using hn
  · rintro ⟨c, t, hr, ha⟩
    have hi : Represents A
        ⟨(normalizedLHA A).initial, lhaZeroValuation⟩
        ⟨A.initial, lhaZeroValuation⟩ := by
      rw [normalized_zero_valuation]
      exact .boundary _ _
    obtain ⟨o, _, ho, hao⟩ := recover_runs A hr ha hi
    exact ⟨o, t, ho, hao⟩

end
end LHA.General
