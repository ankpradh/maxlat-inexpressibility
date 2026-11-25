module

public import LHA.General.ReindexVariables

@[expose] public section

namespace LHA.General
open LHA.Core
noncomputable section

theorem reindex_discrete_iff [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (k : EdgeId) (c c' : LHAConfig Loc Var) :
    CLDiscrete (reindexAutomaton A e) k (reindexConfig e c) (reindexConfig e c') ↔
      CLDiscrete A k c c' := by
  change ((A.edge k).source = c.location ∧
    (mapConstraint (reindexExpression e) (A.edge k).guard).eval
      (reindexValuation e c.valuation) ∧
    c'.location = (A.edge k).target ∧
    reindexValuation e c'.valuation =
      (reindexAssignment e (A.edge k).assignment).apply (reindexValuation e c.valuation) ∧
    (mapConstraint (reindexExpression e) (A.invariant c'.location)).eval
      (reindexValuation e c'.valuation)) ↔ _
  simp only [reindexConstraint_eval, reindexAssignment_apply,
    (reindexValuation_injective e).eq_iff]
  rfl

theorem reindex_CLruns [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (h : CLObservedRuns A c t w c' t') :
    CLObservedRuns (reindexAutomaton A e) (reindexConfig e c) t w
      (reindexConfig e c') t' := by
  induction h with
  | nil => exact .nil _ _
  | flow duration slope hc hrun ih =>
      apply CLObservedRuns.flow duration (reindexValuation e slope)
        ((reindex_continuous_iff A e _ _ slope duration).mpr hc)
      exact ih
  | silent k he hl hrun ih =>
      exact .silent k ((reindex_discrete_iff A e k _ _).mpr he) hl ih
  | visible k he hl hrun ih =>
      exact .visible k ((reindex_discrete_iff A e k _ _).mpr he) hl ih

theorem unindex_CLruns [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var')
    (h : CLObservedRuns (reindexAutomaton A e) c t w c' t') :
    CLObservedRuns A (unindexConfig e c) t w (unindexConfig e c') t' := by
  induction h with
  | @nil c t => exact .nil _ _
  | @flow c c' t t' w duration slope hc hrun ih =>
      let sl : LHValuation Var := fun x => slope (e x)
      have hsl : reindexValuation e sl = slope := by
        funext x
        simp [sl, reindexValuation]
      have hc' : LHAContinuous A c.location (unindexConfig e c).valuation
          duration sl :=
        (reindex_continuous_iff A e _ _ sl duration).mp (by
          rw [hsl]
          have hv : reindexValuation e (unindexConfig e c).valuation = c.valuation := by
            funext x
            simp [reindexValuation, unindexConfig]
          rwa [hv])
      exact .flow duration sl hc' ih
  | silent k he hl hrun ih =>
      have he' := (reindex_discrete_iff A e k (unindexConfig e _) (unindexConfig e _)).mp
        (by simpa only [reindex_unindex_config] using he)
      exact .silent k he' hl ih
  | visible k he hl hrun ih =>
      have he' := (reindex_discrete_iff A e k (unindexConfig e _) (unindexConfig e _)).mp
        (by simpa only [reindex_unindex_config] using he)
      exact .visible k he' hl ih

theorem reindex_CLlanguage_equivalence [Fintype Var] [Fintype Var']
    (A : LinearHybridAutomaton Loc Var Label EdgeId) (e : Var ≃ Var') (w) :
    CLAcceptsObserved (reindexAutomaton A e) w ↔ CLAcceptsObserved A w := by
  constructor
  · rintro ⟨c, t, hr, ha⟩
    exact ⟨unindexConfig e c, t, unindex_CLruns A e hr, ha⟩
  · rintro ⟨c, t, hr, ha⟩
    exact ⟨reindexConfig e c, t, reindex_CLruns A e hr, ha⟩

end
end LHA.General
