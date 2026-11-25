module

public import TPTL.PositiveLatency

/-!
# The MTL consequence

Metric until is translated by freezing the current time and testing the
interval at the until witness. The bound clock is local to each occurrence.
The translation preserves satisfaction under both strict and non-strict until.
-/

@[expose] public section

namespace Temporal.MTL

def NonStrictSat (w : Trace AP) (t : Time) : MTL AP → Prop
  | .atom p => p ∈ w t
  | .neg φ => ¬ NonStrictSat w t φ
  | .and φ ψ => NonStrictSat w t φ ∧ NonStrictSat w t ψ
  | .until φ I ψ =>
      ∃ u : Time, t ≤ u ∧ I.Mem (Time.elapsed t u) ∧ NonStrictSat w u ψ ∧
        ∀ v : Time, t ≤ v → v < u → NonStrictSat w v φ

def NonStrictHolds (w : Trace AP) (φ : MTL AP) : Prop :=
  NonStrictSat w 0 φ

def clockInterval (I : RatInterval) : TPTL AP Unit :=
  match I.upper with
  | none => .clock () (if I.lowerClosed then .ge else .gt) I.lower
  | some u => .and
      (.clock () (if I.lowerClosed then .ge else .gt) I.lower)
      (.clock () (if I.upperClosed then .le else .lt) u)

private theorem sat_clockInterval (I : RatInterval) (w : Trace AP)
    (t : Time) (η : TPTL.Valuation Unit) :
    TPTL.Sat w t η (clockInterval I) ↔ I.Mem ((t : ℝ) - η ()) := by
  rcases I with ⟨l, u, lc, uc⟩
  cases u <;> cases lc <;> cases uc <;>
    simp [clockInterval, TPTL.Sat, ClockCmp.Holds, RatInterval.Mem]

def translate : MTL AP → TPTL AP Unit
  | .atom p => .atom p
  | .neg φ => .neg (translate φ)
  | .and φ ψ => .and (translate φ) (translate ψ)
  | .until φ I ψ => .reset ()
      (.until (translate φ) (.and (translate ψ) (clockInterval I)))

theorem translate_correct (φ : MTL AP) (w : Trace AP)
    (t : Time) (η : TPTL.Valuation Unit) :
    TPTL.Sat w t η (translate φ) ↔ Sat w t φ := by
  induction φ generalizing t η with
  | atom => rfl
  | neg φ ih => exact not_congr (ih t η)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t η) (ihψ t η)
  | «until» φ I ψ ihφ ihψ =>
      simp only [translate, TPTL.Sat, Sat]
      simp_rw [ihφ, ihψ, sat_clockInterval]
      simp only [Function.update_self]
      constructor
      · rintro ⟨u, htu, ⟨hψ, hI⟩, hφ⟩
        exact ⟨u, htu, hI, hψ, hφ⟩
      · rintro ⟨u, htu, hI, hψ, hφ⟩
        exact ⟨u, htu, ⟨hψ, hI⟩, hφ⟩

private theorem nonStrictSat_clockInterval (I : RatInterval) (w : Trace AP)
    (t : Time) (η : TPTL.Valuation Unit) :
    TPTL.NonStrictSat w t η (clockInterval I) ↔ I.Mem ((t : ℝ) - η ()) := by
  rcases I with ⟨l, u, lc, uc⟩
  cases u <;> cases lc <;> cases uc <;>
    simp [clockInterval, TPTL.NonStrictSat, ClockCmp.Holds, RatInterval.Mem]

theorem translate_nonStrict_correct (φ : MTL AP) (w : Trace AP)
    (t : Time) (η : TPTL.Valuation Unit) :
    TPTL.NonStrictSat w t η (translate φ) ↔ NonStrictSat w t φ := by
  induction φ generalizing t η with
  | atom => rfl
  | neg φ ih => exact not_congr (ih t η)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t η) (ihψ t η)
  | «until» φ I ψ ihφ ihψ =>
      simp only [translate, TPTL.NonStrictSat, NonStrictSat]
      simp_rw [ihφ, ihψ, nonStrictSat_clockInterval]
      simp only [Function.update_self]
      constructor
      · rintro ⟨u, htu, ⟨hψ, hI⟩, hφ⟩
        exact ⟨u, htu, hI, hψ, hφ⟩
      · rintro ⟨u, htu, hI, hψ, hφ⟩
        exact ⟨u, htu, ⟨hψ, hI⟩, hφ⟩

theorem not_defines_maximumLatency_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : TPTLQueues.Queue, Holds Q.signal φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hφ⟩
  apply TPTLQueues.not_defines_validQueues_of_pos (Clock := Unit) hδ
  exact ⟨translate φ, fun Q => (translate_correct φ Q.signal 0 (fun _ => 0)).trans (hφ Q)⟩

theorem not_defines_maximumLatency_nonStrict_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ φ : MTL TwoBlockTime.Phase.QueueAtom,
      ∀ Q : TPTLQueues.Queue, NonStrictHolds Q.signal φ ↔ Q.MaxLatency δ := by
  rintro ⟨φ, hφ⟩
  apply TPTLQueues.not_defines_validQueues_nonStrict_of_pos (Clock := Unit) hδ
  exact ⟨translate φ,
    fun Q => (translate_nonStrict_correct φ Q.signal 0 (fun _ => 0)).trans (hφ Q)⟩

end Temporal.MTL
