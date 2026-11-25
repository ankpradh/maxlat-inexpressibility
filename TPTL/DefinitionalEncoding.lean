module

public import TPTL.Semantics

/-!
# Propositions defined within continuous-time TPTL

Definitions are TPTL formulas evaluated with initial clock values zero.
Closed definitions admit direct substitution. General definitions use separate
clock names, so enclosing freeze binders cannot change their initial values.
-/

@[expose] public section

namespace Temporal.TPTL

variable {AP BP Clock : Type*} [DecidableEq Clock]

def FreeClock : TPTL AP Clock → Clock → Prop
  | .atom _, _ => False
  | .clock x _ _, y => y = x
  | .neg φ, y => FreeClock φ y
  | .and φ ψ, y => FreeClock φ y ∨ FreeClock ψ y
  | .until φ ψ, y => FreeClock φ y ∨ FreeClock ψ y
  | .reset x φ, y => y ≠ x ∧ FreeClock φ y

def Closed (φ : TPTL AP Clock) : Prop := ∀ x, ¬ FreeClock φ x

theorem sat_agree_on_free (w : Trace AP) (φ : TPTL AP Clock)
    (t : Time) (v v' : Valuation Clock)
    (h : ∀ x, FreeClock φ x → v x = v' x) :
    Sat w t v φ ↔ Sat w t v' φ := by
  induction φ generalizing t v v' with
  | atom => rfl
  | clock x op c =>
      simp only [Sat, h x rfl]
  | neg φ ih => exact not_congr (ih t v v' h)
  | and φ ψ ihφ ihψ =>
      exact and_congr
        (ihφ t v v' (fun x hx => h x (Or.inl hx)))
        (ihψ t v v' (fun x hx => h x (Or.inr hx)))
  | reset x φ ih =>
      apply ih
      intro y hy
      by_cases hxy : y = x
      · subst y
        simp
      · simp only [Function.update_of_ne hxy]
        exact h y ⟨hxy, hy⟩
  | «until» φ ψ ihφ ihψ =>
      have hφ := fun u => ihφ u v v' (fun x hx => h x (Or.inl hx))
      have hψ := fun u => ihψ u v v' (fun x hx => h x (Or.inr hx))
      simp only [Sat, hφ, hψ]

theorem sat_closed (w : Trace AP) (φ : TPTL AP Clock) (hc : Closed φ)
    (t : Time) (v v' : Valuation Clock) :
    Sat w t v φ ↔ Sat w t v' φ :=
  sat_agree_on_free w φ t v v' (fun x hx => False.elim (hc x hx))

def substitute (θ : BP → TPTL AP Clock) : TPTL BP Clock → TPTL AP Clock
  | .atom p => θ p
  | .clock x op c => .clock x op c
  | .neg φ => .neg (substitute θ φ)
  | .and φ ψ => .and (substitute θ φ) (substitute θ ψ)
  | .until φ ψ => .until (substitute θ φ) (substitute θ ψ)
  | .reset x φ => .reset x (substitute θ φ)

def definedSignal (θ : BP → TPTL AP Clock) (w : Trace AP) : Trace BP :=
  fun t => {p | Sat w t (fun _ => 0) (θ p)}

theorem sat_substitute (θ : BP → TPTL AP Clock)
    (hc : ∀ p, Closed (θ p)) (w : Trace AP) (φ : TPTL BP Clock)
    (t : Time) (v : Valuation Clock) :
    Sat w t v (substitute θ φ) ↔ Sat (definedSignal θ w) t v φ := by
  induction φ generalizing t v with
  | atom p => exact sat_closed w (θ p) (hc p) t v (fun _ => 0)
  | clock => rfl
  | neg φ ih => exact not_congr (ih t v)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t v) (ihψ t v)
  | reset x φ ih => exact ih t (Function.update v x (t : ℝ))
  | «until» φ ψ ihφ ihψ => simp only [substitute, Sat, ihφ, ihψ]

theorem holds_substitute (θ : BP → TPTL AP Clock)
    (hc : ∀ p, Closed (θ p)) (w : Trace AP) (φ : TPTL BP Clock) :
    Holds w (substitute θ φ) ↔ Holds (definedSignal θ w) φ :=
  sat_substitute θ hc w φ 0 (fun _ => 0)

/-! Separate clock names also permit definitions with free clocks. Such clocks
have their stipulated initial value zero and cannot be reset by the formula
using the defined proposition. -/

def renameClocks {Clock' : Type*} (f : Clock → Clock') :
    TPTL AP Clock → TPTL AP Clock'
  | .atom p => .atom p
  | .clock x op c => .clock (f x) op c
  | .neg φ => .neg (renameClocks f φ)
  | .and φ ψ => .and (renameClocks f φ) (renameClocks f ψ)
  | .until φ ψ => .until (renameClocks f φ) (renameClocks f ψ)
  | .reset x φ => .reset (f x) (renameClocks f φ)

theorem sat_renameClocks {Clock' : Type*} [DecidableEq Clock']
    (f : Clock → Clock') (hf : Function.Injective f)
    (w : Trace AP) (φ : TPTL AP Clock) (t : Time) (v : Valuation Clock') :
    Sat w t v (renameClocks f φ) ↔ Sat w t (fun x => v (f x)) φ := by
  induction φ generalizing t v with
  | atom => rfl
  | clock => rfl
  | neg φ ih => exact not_congr (ih t v)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t v) (ihψ t v)
  | «until» φ ψ ihφ ihψ => simp only [renameClocks, Sat, ihφ, ihψ]
  | reset x φ ih =>
      have hv : (fun y => Function.update v (f x) (t : ℝ) (f y)) =
          Function.update (fun y => v (f y)) x (t : ℝ) := by
        funext y
        by_cases hy : y = x
        · subst y; simp
        · simp [Function.update_of_ne hy, Function.update_of_ne (hf.ne hy)]
      simpa only [renameClocks, Sat, hv] using
        ih t (Function.update v (f x) (t : ℝ))

def expandDefinitions {DefinitionClock : Type*}
    (θ : BP → TPTL AP DefinitionClock) :
    TPTL BP Clock → TPTL AP (Sum Clock DefinitionClock)
  | .atom p => renameClocks Sum.inr (θ p)
  | .clock x op c => .clock (.inl x) op c
  | .neg φ => .neg (expandDefinitions θ φ)
  | .and φ ψ => .and (expandDefinitions θ φ) (expandDefinitions θ ψ)
  | .until φ ψ => .until (expandDefinitions θ φ) (expandDefinitions θ ψ)
  | .reset x φ => .reset (.inl x) (expandDefinitions θ φ)

theorem sat_expandDefinitions {DefinitionClock : Type*} [DecidableEq DefinitionClock]
    (θ : BP → TPTL AP DefinitionClock) (w : Trace AP) (φ : TPTL BP Clock)
    (t : Time) (v : Valuation (Sum Clock DefinitionClock))
    (hzero : ∀ x, v (.inr x) = 0) :
    Sat w t v (expandDefinitions θ φ) ↔
      Sat (definedSignal θ w) t (fun x => v (.inl x)) φ := by
  induction φ generalizing t v with
  | atom p =>
      have hv : (fun x => v (.inr x)) = (fun _ => 0) := funext hzero
      simpa only [expandDefinitions, Sat, definedSignal, Set.mem_ofPred_eq, hv] using
        sat_renameClocks Sum.inr Sum.inr_injective w (θ p) t v
  | clock => rfl
  | neg φ ih => exact not_congr (ih t v hzero)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t v hzero) (ihψ t v hzero)
  | «until» φ ψ ihφ ihψ =>
      simp only [expandDefinitions, Sat, ihφ _ _ hzero, ihψ _ _ hzero]
  | reset x φ ih =>
      have hz : ∀ y, Function.update v (.inl x) (t : ℝ) (.inr y) = 0 := by
        intro y
        simpa using hzero y
      have hv : (fun y => Function.update v (.inl x) (t : ℝ) (.inl y)) =
          Function.update (fun y => v (.inl y)) x (t : ℝ) := by
        funext y
        by_cases hy : y = x
        · subst y; simp
        · simp [hy]
      simpa only [expandDefinitions, Sat, hv] using
        ih t (Function.update v (.inl x) (t : ℝ)) hz

theorem holds_expandDefinitions {DefinitionClock : Type*} [DecidableEq DefinitionClock]
    (θ : BP → TPTL AP DefinitionClock) (w : Trace AP) (φ : TPTL BP Clock) :
    Holds w (expandDefinitions θ φ) ↔ Holds (definedSignal θ w) φ :=
  sat_expandDefinitions θ w φ 0 (fun _ => 0) (fun _ => rfl)

end Temporal.TPTL
