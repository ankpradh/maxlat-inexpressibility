module

public import LHA.Words.TimedFoolingFamily

/-! # Arrival prefixes and their nondeterministic continuation relation -/

@[expose] public section

namespace LHA.Words

noncomputable section

structure WindowPrefix (n : ℕ) (T δ : ℝ) where
  times : Fin n → ℝ
  strict : StrictSchedule times
  nonnegative : ∀ i, 0 ≤ times i
  beforeEnd : ∀ i, times i ≤ T
  inWindow : ∀ i, T - δ < times i

structure NondeterministicContinuationRecognizer
    (Cfg : Type) (n : ℕ) (T δ : ℝ) where
  reachable : WindowPrefix n T δ → Set Cfg
  acceptsFrom : Cfg → (Fin n → ℝ) → Prop
  exact : ∀ p dep,
    StrictSchedule dep → After T dep →
      ((∃ c ∈ reachable p, acceptsFrom c dep) ↔
        DeadlineBound p.times dep δ)


end
end LHA.Words
