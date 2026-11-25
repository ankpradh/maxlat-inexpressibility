module

public import TPTL.DefinitionalEncoding

/-! Non-strict continuous until, with the same freeze and clock semantics. -/

@[expose] public section

namespace Temporal.TPTL

variable {AP BP Clock : Type*} [DecidableEq Clock]

def NonStrictSat (w : Trace AP) (t : Time) (v : Valuation Clock) :
    TPTL AP Clock → Prop
  | .atom p => p ∈ w t
  | .clock x op c => op.Holds ((t : ℝ) - v x) c
  | .neg φ => ¬ NonStrictSat w t v φ
  | .and φ ψ => NonStrictSat w t v φ ∧ NonStrictSat w t v ψ
  | .reset x φ => NonStrictSat w t (Function.update v x (t : ℝ)) φ
  | .until φ ψ => ∃ u : Time, t ≤ u ∧ NonStrictSat w u v ψ ∧
      ∀ z : Time, t ≤ z → z < u → NonStrictSat w z v φ

def NonStrictHolds (w : Trace AP) (φ : TPTL AP Clock) : Prop :=
  NonStrictSat w 0 (fun _ => 0) φ

def disjunction (φ ψ : TPTL AP Clock) : TPTL AP Clock :=
  .neg (.and (.neg φ) (.neg ψ))

theorem sat_disjunction (w : Trace AP) (t : Time) (v : Valuation Clock)
    (φ ψ : TPTL AP Clock) :
    Sat w t v (disjunction φ ψ) ↔ Sat w t v φ ∨ Sat w t v ψ := by
  classical
  simp only [disjunction, Sat, not_and_or, not_not]

def nonStrictToStrict : TPTL AP Clock → TPTL AP Clock
  | .atom p => .atom p
  | .clock x op c => .clock x op c
  | .neg φ => .neg (nonStrictToStrict φ)
  | .and φ ψ => .and (nonStrictToStrict φ) (nonStrictToStrict ψ)
  | .reset x φ => .reset x (nonStrictToStrict φ)
  | .until φ ψ => disjunction (nonStrictToStrict ψ)
      (.and (nonStrictToStrict φ) (.until (nonStrictToStrict φ) (nonStrictToStrict ψ)))

theorem sat_nonStrictToStrict (w : Trace AP) (φ : TPTL AP Clock)
    (t : Time) (v : Valuation Clock) :
    Sat w t v (nonStrictToStrict φ) ↔ NonStrictSat w t v φ := by
  induction φ generalizing t v with
  | atom => rfl
  | clock => rfl
  | neg φ ih => exact not_congr (ih t v)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t v) (ihψ t v)
  | reset x φ ih => exact ih t (Function.update v x (t : ℝ))
  | «until» φ ψ ihφ ihψ =>
      simp only [nonStrictToStrict, sat_disjunction, Sat, ihφ, ihψ, NonStrictSat]
      constructor
      · rintro (hnow | ⟨hhere, u, htu, hu, hmid⟩)
        · exact ⟨t, le_rfl, hnow, fun z htz hzt => False.elim ((not_lt_of_ge htz) hzt)⟩
        · refine ⟨u, htu.le, hu, ?_⟩
          intro z htz hzu
          rcases htz.eq_or_lt with rfl | htz
          · exact hhere
          · exact hmid z htz hzu
      · rintro ⟨u, htu, hu, hmid⟩
        rcases htu.eq_or_lt with rfl | htu
        · exact Or.inl hu
        · exact Or.inr ⟨hmid t le_rfl htu, u, htu, hu,
            fun z htz hzu => hmid z htz.le hzu⟩

theorem holds_nonStrictToStrict (w : Trace AP) (φ : TPTL AP Clock) :
    Holds w (nonStrictToStrict φ) ↔ NonStrictHolds w φ :=
  sat_nonStrictToStrict w φ 0 (fun _ => 0)

def nonStrictDefinedSignal (θ : BP → TPTL AP Clock) (w : Trace AP) : Trace BP :=
  fun t => {p | NonStrictSat w t (fun _ => 0) (θ p)}

theorem nonStrictDefinedSignal_eq (θ : BP → TPTL AP Clock) (w : Trace AP) :
    nonStrictDefinedSignal θ w = definedSignal (fun p => nonStrictToStrict (θ p)) w := by
  funext t
  ext p
  exact (sat_nonStrictToStrict w (θ p) t (fun _ => 0)).symm

end Temporal.TPTL
