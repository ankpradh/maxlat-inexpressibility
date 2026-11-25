module

public import LHA.Words.ContinuationLowerBound

/-!
# The strict maxlat fooling relation

For each arrival prefix, retain only configurations from which its own
deadline suffix is accepted.  On a coordinatewise antichain of prefixes these
sets are nonempty and pairwise disjoint.  This is the automata-theoretic part
of the dimension argument for linear hybrid automata.
-/

@[expose] public section

namespace LHA.Core

open LHA.Words

noncomputable section

def Crossing {n : ℕ} (left right : Fin n → ℝ) : Prop :=
  (∃ i, left i < right i) ∧ (∃ j, right j < left j)

theorem crossing_ne {n : ℕ} {left right : Fin n → ℝ}
    (hcross : Crossing left right) : left ≠ right := by
  intro h
  obtain ⟨i, hi⟩ := hcross.1
  rw [h] at hi
  exact (lt_irrefl _ hi)

theorem crossing_rejects_both_crossed_suffixes {n : ℕ}
    {left right : Fin n → ℝ} (hcross : Crossing left right) (δ : ℝ) :
    ¬ DeadlineBound left (deadlineSuffix right δ) δ ∧
      ¬ DeadlineBound right (deadlineSuffix left δ) δ := by
  constructor
  · obtain ⟨i, hi⟩ := hcross.1
    exact (later_suffix_distinguishes hi δ).2
  · obtain ⟨i, hi⟩ := hcross.2
    exact (later_suffix_distinguishes hi δ).2

def UsefulConfigurations
    (R : NondeterministicContinuationRecognizer Cfg n T δ)
    (p : WindowPrefix n T δ) : Set Cfg :=
  {c | c ∈ R.reachable p ∧
    R.acceptsFrom c (deadlineSuffix p.times δ)}

theorem usefulConfigurations_nonempty
    (R : NondeterministicContinuationRecognizer Cfg n T δ)
    (p : WindowPrefix n T δ) :
    (UsefulConfigurations R p).Nonempty := by
  have hstrict := deadlineSuffix_strict p.strict δ
  have hafter := deadlineSuffix_after p.inWindow
  have haccepts :
      ∃ c ∈ R.reachable p,
        R.acceptsFrom c (deadlineSuffix p.times δ) :=
    (R.exact p (deadlineSuffix p.times δ) hstrict hafter).2
      (deadlineBound_own_suffix p.times δ)
  exact haccepts

theorem usefulConfigurations_pairwise_disjoint
    (R : NondeterministicContinuationRecognizer Cfg n T δ)
    {left right : WindowPrefix n T δ}
    (hcross : Crossing left.times right.times) :
    Disjoint (UsefulConfigurations R left)
      (UsefulConfigurations R right) := by
  rw [Set.disjoint_left]
  intro c hleft hright
  rcases hleft with ⟨hreachLeft, hacceptLeft⟩
  rcases hright with ⟨hreachRight, hacceptRight⟩
  have hrightSuffixStrict := deadlineSuffix_strict right.strict δ
  have hrightSuffixAfter := deadlineSuffix_after right.inWindow
  have hcrossReject := (crossing_rejects_both_crossed_suffixes hcross δ).1
  have hcrossAccepted :
      ∃ c ∈ R.reachable left,
        R.acceptsFrom c (deadlineSuffix right.times δ) :=
    ⟨c, hreachLeft, hacceptRight⟩
  exact hcrossReject
    ((R.exact left (deadlineSuffix right.times δ)
      hrightSuffixStrict hrightSuffixAfter).1 hcrossAccepted)

end

end LHA.Core
