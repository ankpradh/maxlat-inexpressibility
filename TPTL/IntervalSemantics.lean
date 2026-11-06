import TPTL.NonStrict
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Interval-based continuous TPTL

A timed state sequence consists of nonempty convex intervals covering all
nonnegative real times, in their temporal order. Singleton intervals are
allowed. Consecutive intervals are adjacent, as proved below. These are the
timed state sequences of Bouyer--Chevalier--Markey, Section 2.2.

Satisfaction is defined independently on the sequence. The correspondence
with signal satisfaction holds at every time and every clock valuation.
-/

namespace Temporal

structure TimedStateSequence (AP : Type*) where
  interval : ℕ → Set Time
  label : ℕ → Set AP
  nonempty : ∀ n, (interval n).Nonempty
  convex : ∀ n, (interval n).OrdConnected
  ordered : ∀ {i j}, i < j → ∀ {t u}, t ∈ interval i → u ∈ interval j → t < u
  covers : ∀ t, ∃ n, t ∈ interval n

namespace TimedStateSequence

variable {AP Clock : Type*}

theorem index_unique (κ : TimedStateSequence AP) {t : Time} {i j : ℕ}
    (hi : t ∈ κ.interval i) (hj : t ∈ κ.interval j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (lt_irrefl t (κ.ordered h hi hj))
  · exact h
  · exact False.elim (lt_irrefl t (κ.ordered h hj hi))

theorem consecutive_disjoint (κ : TimedStateSequence AP) (n : ℕ) :
    Disjoint (κ.interval n) (κ.interval (n + 1)) := by
  rw [Set.disjoint_left]
  intro t ht hu
  have := κ.index_unique ht hu
  omega

theorem consecutive_convex (κ : TimedStateSequence AP) (n : ℕ) :
    (κ.interval n ∪ κ.interval (n + 1)).OrdConnected := by
  constructor
  intro t ht u hu z hz
  obtain ⟨i, hi⟩ := κ.covers z
  have hn : n ≤ i := by
    by_contra h
    have hlt : i < n := by omega
    rcases ht with ht | ht
    · exact (not_lt_of_ge hz.1) (κ.ordered hlt hi ht)
    · exact (not_lt_of_ge hz.1) (κ.ordered (by omega) hi ht)
  have hm : i ≤ n + 1 := by
    by_contra h
    have hlt : n + 1 < i := by omega
    rcases hu with hu | hu
    · exact (not_lt_of_ge hz.2) (κ.ordered (by omega) hu hi)
    · exact (not_lt_of_ge hz.2) (κ.ordered hlt hu hi)
  have : i = n ∨ i = n + 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

/-- Consecutive ordering suffices for the ordering field. -/
theorem ordered_of_consecutive (I : ℕ → Set Time)
    (hne : ∀ n, (I n).Nonempty)
    (hnext : ∀ n, ∀ {t u}, t ∈ I n → u ∈ I (n + 1) → t < u) :
    ∀ {i j}, i < j → ∀ {t u}, t ∈ I i → u ∈ I j → t < u := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
      intro t u ht hu
      by_cases h : i = j
      · subst j
        exact hnext i ht hu
      · obtain ⟨v, hv⟩ := hne j
        exact lt_trans (ih (by omega) ht hv) (hnext j hv hu)

/-- The extensional signal does not depend on how equal-labelled intervals
are subdivided. -/
def signal (κ : TimedStateSequence AP) : Trace AP :=
  fun t => {p | ∃ n, t ∈ κ.interval n ∧ p ∈ κ.label n}

theorem signal_on_interval (κ : TimedStateSequence AP) {n : ℕ} {t : Time}
    (ht : t ∈ κ.interval n) : κ.signal t = κ.label n := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    simpa [κ.index_unique hi ht] using hp
  · intro hp
    exact ⟨n, ht, hp⟩

variable [DecidableEq Clock]

def Sat (κ : TimedStateSequence AP) (t : Time) (η : TPTL.Valuation Clock) :
    TPTL AP Clock → Prop
  | .atom p => ∃ n, t ∈ κ.interval n ∧ p ∈ κ.label n
  | .and φ ψ => κ.Sat t η φ ∧ κ.Sat t η ψ
  | .neg φ => ¬ κ.Sat t η φ
  | .until φ ψ => ∃ u : Time, t < u ∧ κ.Sat u η ψ ∧
      ∀ z : Time, t < z → z < u → κ.Sat z η φ
  | .clock x op c => op.Holds ((t : ℝ) - η x) c
  | .reset x φ => κ.Sat t (Function.update η x (t : ℝ)) φ

def Holds (κ : TimedStateSequence AP) (φ : TPTL AP Clock) : Prop :=
  κ.Sat 0 (fun _ => 0) φ

theorem sat_iff_signal (κ : TimedStateSequence AP) (φ : TPTL AP Clock)
    (t : Time) (η : TPTL.Valuation Clock) :
    κ.Sat t η φ ↔ TPTL.Sat κ.signal t η φ := by
  induction φ generalizing t η with
  | atom p => rfl
  | clock x op c => rfl
  | neg φ ih => simp only [Sat, TPTL.Sat, ih]
  | and φ ψ ihφ ihψ => simp only [Sat, TPTL.Sat, ihφ, ihψ]
  | «until» φ ψ ihφ ihψ => simp only [Sat, TPTL.Sat, ihφ, ihψ]
  | reset x φ ih => exact ih _ _

theorem holds_iff_signal (κ : TimedStateSequence AP) (φ : TPTL AP Clock) :
    κ.Holds φ ↔ TPTL.Holds κ.signal φ := κ.sat_iff_signal φ 0 _

def NonStrictSat (κ : TimedStateSequence AP) (t : Time)
    (η : TPTL.Valuation Clock) : TPTL AP Clock → Prop
  | .atom p => ∃ n, t ∈ κ.interval n ∧ p ∈ κ.label n
  | .and φ ψ => κ.NonStrictSat t η φ ∧ κ.NonStrictSat t η ψ
  | .neg φ => ¬ κ.NonStrictSat t η φ
  | .until φ ψ => ∃ u : Time, t ≤ u ∧ κ.NonStrictSat u η ψ ∧
      ∀ z : Time, t ≤ z → z < u → κ.NonStrictSat z η φ
  | .clock x op c => op.Holds ((t : ℝ) - η x) c
  | .reset x φ => κ.NonStrictSat t (Function.update η x (t : ℝ)) φ

def NonStrictHolds (κ : TimedStateSequence AP) (φ : TPTL AP Clock) : Prop :=
  κ.NonStrictSat 0 (fun _ => 0) φ

theorem nonStrictSat_iff_signal (κ : TimedStateSequence AP) (φ : TPTL AP Clock)
    (t : Time) (η : TPTL.Valuation Clock) :
    κ.NonStrictSat t η φ ↔ TPTL.NonStrictSat κ.signal t η φ := by
  induction φ generalizing t η with
  | atom p => rfl
  | clock x op c => rfl
  | neg φ ih => simp only [NonStrictSat, TPTL.NonStrictSat, ih]
  | and φ ψ ihφ ihψ => simp only [NonStrictSat, TPTL.NonStrictSat, ihφ, ihψ]
  | «until» φ ψ ihφ ihψ => simp only [NonStrictSat, TPTL.NonStrictSat, ihφ, ihψ]
  | reset x φ ih => exact ih _ _

theorem nonStrictHolds_iff_signal (κ : TimedStateSequence AP) (φ : TPTL AP Clock) :
    κ.NonStrictHolds φ ↔ TPTL.NonStrictHolds κ.signal φ :=
  κ.nonStrictSat_iff_signal φ 0 _

/-- Explicit definitions commute with satisfaction on intervals, including
occurrences inside freeze and until. No assumption is made about a shared
partition of the input and output signals. -/
theorem sat_expandDefinitions {BP DefinitionClock : Type*}
    [DecidableEq DefinitionClock]
    (κ : TimedStateSequence AP) (κ' : TimedStateSequence BP)
    (θ : BP → TPTL AP DefinitionClock)
    (hκ' : κ'.signal = TPTL.definedSignal θ κ.signal)
    (φ : TPTL BP Clock) (t : Time)
    (η : TPTL.Valuation (Sum Clock DefinitionClock))
    (hzero : ∀ x, η (.inr x) = 0) :
    κ.Sat t η (TPTL.expandDefinitions θ φ) ↔
      κ'.Sat t (fun x => η (.inl x)) φ := by
  rw [κ.sat_iff_signal, κ'.sat_iff_signal, hκ',
    TPTL.sat_expandDefinitions θ κ.signal φ t η hzero]

end TimedStateSequence
end Temporal
