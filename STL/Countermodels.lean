module

public import STL.Continuous
public import STL.UnitCountermodels

/-!
# Maximum-latency countermodels for continuous-time STL

Countermodels are finite lists of timestamped arrivals and departures.
Counts include every occurrence at or before the queried real time.
Repeated timestamps represent distinct simultaneous event occurrences.
The resulting numerical signals are defined on the whole time domain,
including their constant tails.
-/

@[expose] public section

namespace STL

open Common.Queue

noncomputable section

abbrev Word := List (ℝ × Event)

def Timed (w : Word) : Prop :=
  (∀ q ∈ w, 0 ≤ q.1) ∧ w.Pairwise (fun q q' => q.1 ≤ q'.1)

def count (w : Word) (e : Event) (t : ℝ) : ℕ :=
  (w.filter fun q => decide (q.2 = e ∧ q.1 ≤ t)).length

def signal (w : Word) (t : ℝ) : ℝ × ℝ :=
  ((count w .arrival t : ℝ), (count w .departure t : ℝ))

def Valid (w : Word) : Prop :=
  Timed w ∧ ∀ t, 0 ≤ t → count w .departure t ≤ count w .arrival t

def MaximumLatency (Δ : ℝ) (w : Word) : Prop :=
  ∀ t, 0 ≤ t → count w .arrival t ≤ count w .departure (t + Δ)

def EventuallyEmpty (w : Word) : Prop :=
  ∃ H, 0 ≤ H ∧ ∀ t, H ≤ t → count w .arrival t = count w .departure t

def EveryArrivalDeparts (w : Word) : Prop :=
  ∀ t, 0 ≤ t → ∃ u, t ≤ u ∧ count w .arrival t ≤ count w .departure u

def batch (t : ℝ) (n : ℕ) (e : Event) : Word :=
  List.replicate n (t, e)

@[simp] theorem count_append (w w' : Word) (e : Event) (t : ℝ) :
    count (w ++ w') e t = count w e t + count w' e t := by
  simp [count, List.filter_append]

@[simp] theorem count_batch (τ : ℝ) (n : ℕ) (e e' : Event) (t : ℝ) :
    count (batch τ n e') e t = if e' = e then step τ n t else 0 := by
  classical
  by_cases he : e' = e <;> by_cases ht : τ ≤ t <;>
    simp [count, batch, step, he, ht]

@[simp] theorem count_cons (q : ℝ × Event) (w : Word) (e : Event) (t : ℝ) :
    count (q :: w) e t =
      (if q.2 = e ∧ q.1 ≤ t then 1 else 0) + count w e t := by
  classical
  by_cases h : q.2 = e ∧ q.1 ≤ t <;>
    simp [count, h, Nat.add_comm]

theorem count_isClock (w : Word) (e : Event) : IsClock (count w e) := by
  induction w with
  | nil =>
      convert isClock_step 0 0 using 1
      funext t
      simp [count, step]
  | cons q w ih =>
      have hhead : IsClock (fun t : ℝ => if q.2 = e ∧ q.1 ≤ t then 1 else 0) := by
        by_cases he : q.2 = e
        · convert isClock_step q.1 1 using 1
          funext t
          simp [step, he]
        · convert isClock_step 0 0 using 1
          funext t
          simp [step, he]
      convert isClock_add hhead ih using 1
      funext t
      exact count_cons q w e t

theorem count_le_length (w : Word) (e : Event) (t : ℝ) :
    count w e t ≤ w.length :=
  List.length_filter_le _ _

theorem everyArrivalDeparts_of_eventuallyEmpty {w : Word}
    (h : EventuallyEmpty w) : EveryArrivalDeparts w := by
  obtain ⟨H, hH, htail⟩ := h
  intro t ht
  refine ⟨max t H, le_max_left _ _, ?_⟩
  rw [← htail (max t H) (le_max_right _ _)]
  exact (count_isClock w .arrival).1 (le_max_left _ _)

def goodWord (Δ : ℝ) (C s : ℕ) : Word :=
  batch (Δ * 1) s .arrival ++ batch (Δ * (3 / 2)) (C - s) .arrival ++
    batch (Δ * 2) s .departure ++ batch (Δ * (5 / 2)) (C - s) .departure

def badWord (Δ : ℝ) (C r s : ℕ) : Word :=
  batch (Δ * 1) s .arrival ++ batch (Δ * (3 / 2)) (C - s) .arrival ++
    batch (Δ * 2) r .departure ++ batch (Δ * (5 / 2)) (C - r) .departure

theorem step_scaled {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) (n : ℕ) (t : ℝ) :
    step (Δ * τ) n t = step τ n (t / Δ) := by
  have h : Δ * τ ≤ t ↔ τ ≤ t / Δ := by
    rw [le_div_iff₀ hΔ]
    rw [mul_comm Δ τ]
  simp only [step, h]

theorem step_one_scaled {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) (t : ℝ) :
    step Δ n t = step 1 n (t / Δ) := by
  simpa only [mul_one] using step_scaled hΔ 1 n t

theorem count_goodWord {Δ : ℝ} (hΔ : 0 < Δ) (C s : ℕ) (e : Event) (t : ℝ) :
    count (goodWord Δ C s) e t = (UnitCountermodels.goodTrace C s).count e (t / Δ) := by
  cases e <;>
    simp [goodWord, step_scaled hΔ, step_one_scaled hΔ, UnitCountermodels.goodTrace,
      UnitCountermodels.numericalTrace, UnitCountermodels.arrivalCount,
      UnitCountermodels.goodDepartureCount]

theorem count_badWord {Δ : ℝ} (hΔ : 0 < Δ) (C r s : ℕ) (e : Event) (t : ℝ) :
    count (badWord Δ C r s) e t = (UnitCountermodels.badTrace C r s).count e (t / Δ) := by
  cases e <;>
    simp [badWord, step_scaled hΔ, step_one_scaled hΔ, UnitCountermodels.badTrace,
      UnitCountermodels.numericalTrace, UnitCountermodels.arrivalCount,
      UnitCountermodels.badDepartureCount]

theorem timed_four_batches (t₁ t₂ t₃ t₄ : ℝ) (n₁ n₂ n₃ n₄ : ℕ)
    (e₁ e₂ e₃ e₄ : Event)
    (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) (h₃₄ : t₃ ≤ t₄) :
    Timed (batch t₁ n₁ e₁ ++ batch t₂ n₂ e₂ ++
      batch t₃ n₃ e₃ ++ batch t₄ n₄ e₄) := by
  have h₂ := h₁.trans h₁₂
  have h₃ := h₂.trans h₂₃
  have h₄ := h₃.trans h₃₄
  have h₁₃ := h₁₂.trans h₂₃
  have h₁₄ := h₁₃.trans h₃₄
  have h₂₄ := h₂₃.trans h₃₄
  simp [Timed, batch, List.pairwise_append, List.mem_replicate]
  aesop

theorem timed_goodWord {Δ : ℝ} (hΔ : 0 < Δ) (C s : ℕ) :
    Timed (goodWord Δ C s) := by
  apply timed_four_batches
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem timed_badWord {Δ : ℝ} (hΔ : 0 < Δ) (C r s : ℕ) :
    Timed (badWord Δ C r s) := by
  apply timed_four_batches
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem valid_goodWord {Δ : ℝ} (hΔ : 0 < Δ) {C s : ℕ} (hsC : s ≤ C) :
    Valid (goodWord Δ C s) := by
  refine ⟨timed_goodWord hΔ C s, ?_⟩
  intro t ht
  rw [count_goodWord hΔ, count_goodWord hΔ]
  exact (UnitCountermodels.good_valid hsC).2 (t / Δ) (div_nonneg ht hΔ.le)

theorem valid_badWord {Δ : ℝ} (hΔ : 0 < Δ) {C r s : ℕ}
    (hrC : r ≤ C) (hsC : s ≤ C) : Valid (badWord Δ C r s) := by
  refine ⟨timed_badWord hΔ C r s, ?_⟩
  intro t ht
  rw [count_badWord hΔ, count_badWord hΔ]
  exact (UnitCountermodels.bad_valid hrC hsC).2 (t / Δ) (div_nonneg ht hΔ.le)

theorem maximumLatency_goodWord {Δ : ℝ} (hΔ : 0 < Δ) {C s : ℕ}
    (hsC : s ≤ C) : MaximumLatency Δ (goodWord Δ C s) := by
  intro t ht
  obtain ⟨u, hu0, hu, hc⟩ :=
    UnitCountermodels.good_maxLat hsC (t / Δ) (div_nonneg ht hΔ.le)
  have htime : (t + Δ) / Δ = t / Δ + 1 := by
    rw [add_div, div_self hΔ.ne']
  rw [count_goodWord hΔ, count_goodWord hΔ]
  exact hc.trans (((UnitCountermodels.good_valid hsC).1 .departure).1
    (by simpa [htime] using hu))

theorem not_maximumLatency_badWord {Δ : ℝ} (hΔ : 0 < Δ) {C r s : ℕ}
    (hrs : r < s) : ¬ MaximumLatency Δ (badWord Δ C r s) := by
  intro h
  have hc := h Δ hΔ.le
  rw [count_badWord hΔ, count_badWord hΔ] at hc
  have htwo : (Δ + Δ) / Δ = 2 := by
    rw [add_div, div_self hΔ.ne']
    norm_num
  rw [div_self hΔ.ne', htwo] at hc
  norm_num [UnitCountermodels.badTrace, UnitCountermodels.numericalTrace,
    UnitCountermodels.arrivalCount, UnitCountermodels.badDepartureCount, step] at hc
  omega

theorem eventuallyEmpty_goodWord {Δ : ℝ} (hΔ : 0 < Δ) {C s : ℕ}
    (hsC : s ≤ C) : EventuallyEmpty (goodWord Δ C s) := by
  refine ⟨Δ * (5 / 2), by positivity, ?_⟩
  intro t ht
  have h₅ : (5 / 2 : ℝ) ≤ t / Δ := by
    apply (le_div_iff₀ hΔ).mpr
    simpa [mul_comm] using ht
  have h₃ : (3 / 2 : ℝ) ≤ t / Δ := by linarith
  have h₂ : (2 : ℝ) ≤ t / Δ := by linarith
  have h₁ : (1 : ℝ) ≤ t / Δ := by linarith
  rw [count_goodWord hΔ, count_goodWord hΔ]
  simp [UnitCountermodels.goodTrace, UnitCountermodels.numericalTrace,
    UnitCountermodels.arrivalCount, UnitCountermodels.goodDepartureCount, step,
    h₁, h₂, h₃, h₅, Nat.add_sub_of_le hsC]

theorem eventuallyEmpty_badWord {Δ : ℝ} (hΔ : 0 < Δ) {C r s : ℕ}
    (hrC : r ≤ C) (hsC : s ≤ C) : EventuallyEmpty (badWord Δ C r s) := by
  refine ⟨Δ * (5 / 2), by positivity, ?_⟩
  intro t ht
  have h₅ : (5 / 2 : ℝ) ≤ t / Δ := by
    apply (le_div_iff₀ hΔ).mpr
    simpa [mul_comm] using ht
  have h₃ : (3 / 2 : ℝ) ≤ t / Δ := by linarith
  have h₂ : (2 : ℝ) ≤ t / Δ := by linarith
  have h₁ : (1 : ℝ) ≤ t / Δ := by linarith
  rw [count_badWord hΔ, count_badWord hΔ]
  simp [UnitCountermodels.badTrace, UnitCountermodels.numericalTrace,
    UnitCountermodels.arrivalCount, UnitCountermodels.badDepartureCount, step,
    h₁, h₂, h₃, h₅, Nat.add_sub_of_le hsC, Nat.add_sub_of_le hrC]

theorem signal_goodWord {Δ : ℝ} (hΔ : 0 < Δ) (C s : ℕ) (t : ℝ) :
    signal (goodWord Δ C s) t =
      UnitCountermodels.numericalSignal (UnitCountermodels.goodTrace C s) (t / Δ) := by
  simp [signal, count_goodWord hΔ, UnitCountermodels.numericalSignal, arrivals, departures]

theorem signal_badWord {Δ : ℝ} (hΔ : 0 < Δ) (C r s : ℕ) (t : ℝ) :
    signal (badWord Δ C r s) t =
      UnitCountermodels.numericalSignal (UnitCountermodels.badTrace C r s) (t / Δ) := by
  simp [signal, count_badWord hΔ, UnitCountermodels.numericalSignal, arrivals, departures]

theorem signalsAgree_countermodels {Δ : ℝ} (hΔ : 0 < Δ) {φ : Formula} {C r s : ℕ}
    (hrs : r < s) (hsC : s < C)
    (hprofile : AtomsAgree (atoms φ) ((C : ℝ), (r : ℝ)) ((C : ℝ), (s : ℝ))) :
    SignalsAgree φ (signal (goodWord Δ C s)) (signal (badWord Δ C r s)) := by
  intro t ht p hp
  have hatom : UnitCountermodels.AtomsAgree [p]
      ((C : ℝ), (r : ℝ)) ((C : ℝ), (s : ℝ)) := by
    intro q hq
    have hqp : q = p := by simpa using hq
    subst q
    exact hprofile p hp
  rw [signal_goodWord hΔ, signal_badWord hΔ]
  exact UnitCountermodels.signals_agree hatom hrs hsC (t / Δ) p
    (by simp)

theorem countermodels (φ : Formula) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ K L : Word,
      Valid K ∧ Valid L ∧ EveryArrivalDeparts K ∧ EveryArrivalDeparts L ∧
      MaximumLatency Δ K ∧ ¬ MaximumLatency Δ L ∧
      SignalsAgree φ (signal K) (signal L) ∧
      ∀ convention t, 0 ≤ t →
        (sat convention (signal K) φ t ↔ sat convention (signal L) φ t) := by
  obtain ⟨C, r, s, hrs, hsC, hprofile⟩ := separating_counts φ
  have hsC' := hsC.le
  have hrC : r ≤ C := hrs.le.trans hsC'
  have hagree := signalsAgree_countermodels hΔ hrs hsC hprofile
  refine ⟨goodWord Δ C s, badWord Δ C r s,
    valid_goodWord hΔ hsC', valid_badWord hΔ hrC hsC',
    everyArrivalDeparts_of_eventuallyEmpty (eventuallyEmpty_goodWord hΔ hsC'),
    everyArrivalDeparts_of_eventuallyEmpty (eventuallyEmpty_badWord hΔ hrC hsC'),
    maximumLatency_goodWord hΔ hsC', not_maximumLatency_badWord hΔ hrs,
    hagree, ?_⟩
  intro convention t ht
  exact sat_congr convention φ hagree t ht

/-- Expressibility on all valid finite queue traces, evaluated at time zero.
Failure on this subclass also excludes expressibility on all locally finite
queue traces, since the latter class contains every finite countermodel. -/
def Expresses (convention : UntilConvention) (Δ : ℝ) (φ : Formula) : Prop :=
  ∀ w, Valid w → (sat convention (signal w) φ 0 ↔ MaximumLatency Δ w)

theorem no_STL_defines_maximumLatency (convention : UntilConvention)
    (Δ : ℝ) (hΔ : 0 < Δ) : ¬ ∃ φ, Expresses convention Δ φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨K, L, hK, hL, hdepartK, hdepartL, hmaxK, hmaxL, hagree, hsame⟩ :=
    countermodels φ Δ hΔ
  have hsatK := (hφ K hK).mpr hmaxK
  have hsatL := (hsame convention 0 (by norm_num)).mp hsatK
  exact hmaxL ((hφ L hL).mp hsatL)

theorem no_STL_defines_maximumLatency_even_when_every_arrival_departs
    (convention : UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w, Valid w → EveryArrivalDeparts w →
      (sat convention (signal w) φ 0 ↔ MaximumLatency Δ w) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨K, L, hK, hL, hdepartK, hdepartL, hmaxK, hmaxL, hagree, hsame⟩ :=
    countermodels φ Δ hΔ
  have hsatK := (hφ K hK hdepartK).mpr hmaxK
  have hsatL := (hsame convention 0 (by norm_num)).mp hsatK
  exact hmaxL ((hφ L hL hdepartL).mp hsatL)

theorem no_pointwise_transformation_defines_maximumLatency
    (g : (ℝ × ℝ) → ℝ × ℝ) (convention : UntilConvention)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w, Valid w →
      (sat convention (fun t => g (signal w t)) φ 0 ↔ MaximumLatency Δ w) := by
  rintro ⟨φ, hφ⟩
  apply no_STL_defines_maximumLatency convention Δ hΔ
  refine ⟨composePredicates g φ, ?_⟩
  intro w hw
  exact (sat_composePredicates g convention (signal w) φ 0).trans (hφ w hw)

end

end STL
