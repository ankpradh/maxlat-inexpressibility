module

public import Common.Queue

/-!
# Unit-bound countermodels and their cumulative counts

These step functions are used to calculate the counts of the timestamped
countermodels at an arbitrary positive latency bound.
-/

@[expose] public section

namespace STL.UnitCountermodels

open Common.Queue

noncomputable section

abbrev SignalValue := ℝ × ℝ
abbrev Predicate := SignalValue → Prop

def AtomsAgree (ps : List Predicate) (x y : SignalValue) : Prop :=
  ∀ p, p ∈ ps → (p x ↔ p y)

def SignalsAgree (ps : List Predicate) (s₁ s₂ : Time → SignalValue) : Prop :=
  ∀ t, AtomsAgree ps (s₁ t) (s₂ t)

/-! ## Formula-dependent queue traces -/

def arrivalCount (A g : ℕ) (t : Time) : ℕ :=
  step 1 g t + step (3 / 2) (A - g) t

def goodDepartureCount (A g : ℕ) (t : Time) : ℕ :=
  step 2 g t + step (5 / 2) (A - g) t

def badDepartureCount (A b : ℕ) (t : Time) : ℕ :=
  step 2 b t + step (5 / 2) (A - b) t

def numericalTrace (a d : Time → ℕ) : Trace where
  count
    | .arrival => a
    | .departure => d

def goodTrace (A g : ℕ) : Trace :=
  numericalTrace (arrivalCount A g) (goodDepartureCount A g)

def badTrace (A b g : ℕ) : Trace :=
  numericalTrace (arrivalCount A g) (badDepartureCount A b)

def numericalSignal (w : Trace) (t : Time) : SignalValue :=
  ((arrivals w t : ℝ), (departures w t : ℝ))

theorem good_valid {A g : ℕ} (hgA : g ≤ A) : ValidTrace (goodTrace A g) := by
  constructor
  · intro e
    cases e with
    | arrival => exact isClock_add (isClock_step 1 g) (isClock_step (3 / 2) (A - g))
    | departure => exact isClock_add (isClock_step 2 g) (isClock_step (5 / 2) (A - g))
  · intro t ht0
    by_cases h5 : (5 / 2 : Time) ≤ t
    · have h3 : (3 / 2 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      have h2 : (2 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      have h1 : (1 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      simp [arrivals, departures, goodTrace, numericalTrace, arrivalCount,
        goodDepartureCount, step, h5, h3, h2, h1, Nat.add_sub_of_le hgA]
    · by_cases h2 : (2 : Time) ≤ t
      · have h3 : (3 / 2 : Time) ≤ t := by linarith
        have h1 : (1 : Time) ≤ t := by linarith
        simpa [arrivals, departures, goodTrace, numericalTrace, arrivalCount,
          goodDepartureCount, step, h5, h3, h2, h1,
          Nat.add_sub_of_le hgA] using hgA
      · by_cases h3 : (3 / 2 : Time) ≤ t
        · have h1 : (1 : Time) ≤ t := by norm_num at h3 ⊢; linarith
          simp [arrivals, departures, goodTrace, numericalTrace, arrivalCount,
            goodDepartureCount, step, h5, h3, h2, h1]
        · by_cases h1 : (1 : Time) ≤ t <;>
            simp [arrivals, departures, goodTrace, numericalTrace, arrivalCount,
              goodDepartureCount, step, h5, h3, h2, h1]

theorem bad_valid {A b g : ℕ} (hbA : b ≤ A) (hgA : g ≤ A) :
    ValidTrace (badTrace A b g) := by
  constructor
  · intro e
    cases e with
    | arrival => exact isClock_add (isClock_step 1 g) (isClock_step (3 / 2) (A - g))
    | departure => exact isClock_add (isClock_step 2 b) (isClock_step (5 / 2) (A - b))
  · intro t ht0
    by_cases h5 : (5 / 2 : Time) ≤ t
    · have h3 : (3 / 2 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      have h2 : (2 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      have h1 : (1 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      simp [arrivals, departures, badTrace, numericalTrace, arrivalCount,
        badDepartureCount, step, h5, h3, h2, h1,
        Nat.add_sub_of_le hbA, Nat.add_sub_of_le hgA]
    · by_cases h2 : (2 : Time) ≤ t
      · have h3 : (3 / 2 : Time) ≤ t := by linarith
        have h1 : (1 : Time) ≤ t := by linarith
        simpa [arrivals, departures, badTrace, numericalTrace, arrivalCount,
          badDepartureCount, step, h5, h3, h2, h1,
          Nat.add_sub_of_le hgA] using hbA
      · by_cases h3 : (3 / 2 : Time) ≤ t
        · have h1 : (1 : Time) ≤ t := by norm_num at h3 ⊢; linarith
          simp [arrivals, departures, badTrace, numericalTrace, arrivalCount,
            badDepartureCount, step, h5, h3, h2, h1]
        · by_cases h1 : (1 : Time) ≤ t <;>
            simp [arrivals, departures, badTrace, numericalTrace, arrivalCount,
              badDepartureCount, step, h5, h3, h2, h1]

theorem good_maxLat {A g : ℕ} (hgA : g ≤ A) : MaxLat (goodTrace A g) 1 := by
  intro t ht0
  by_cases h3 : (3 / 2 : Time) ≤ t
  · have h1 : (1 : Time) ≤ t := by norm_num at h3 ⊢; linarith
    have htotal : g + (A - g) = A := Nat.add_sub_of_le hgA
    refine ⟨5 / 2, by norm_num, by linarith, ?_⟩
    norm_num [arrivals, departures, goodTrace, numericalTrace, arrivalCount,
      goodDepartureCount, step, h3, h1, htotal]
  · by_cases h1 : (1 : Time) ≤ t
    · refine ⟨2, by norm_num, by linarith, ?_⟩
      have hnot3 : ¬ (3 / 2 : Time) ≤ t := h3
      norm_num [arrivals, departures, goodTrace, numericalTrace, arrivalCount,
        goodDepartureCount, step, h1, hnot3]
    · refine ⟨0, by norm_num, by linarith, ?_⟩
      simp [arrivals, goodTrace, numericalTrace, arrivalCount, step, h1, h3]

theorem bad_not_maxLat {A b g : ℕ} (hbg : b < g) :
    ¬ MaxLat (badTrace A b g) 1 := by
  intro h
  obtain ⟨u, hu0, hu, hcount⟩ := h 1 (by norm_num)
  have hu2 : u ≤ (2 : Time) := by linarith
  have hnot5 : ¬ (5 / 2 : Time) ≤ u := by norm_num at hu2 ⊢; linarith
  by_cases h2 : (2 : Time) ≤ u
  · simp [arrivals, departures, badTrace, numericalTrace, arrivalCount,
      badDepartureCount, step, h2, hnot5] at hcount
    omega
  · simp [arrivals, departures, badTrace, numericalTrace, arrivalCount,
      badDepartureCount, step, h2, hnot5] at hcount
    omega

theorem signals_agree {ps : List Predicate} {A b g : ℕ}
    (hagree : AtomsAgree ps ((A : ℝ), (b : ℝ)) ((A : ℝ), (g : ℝ)))
    (hbg : b < g) (hgA : g < A) :
    SignalsAgree ps (numericalSignal (goodTrace A g))
      (numericalSignal (badTrace A b g)) := by
  intro t p hp
  by_cases h2 : (2 : Time) ≤ t
  · by_cases h5 : (5 / 2 : Time) ≤ t
    · have h3 : (3 / 2 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      have h1 : (1 : Time) ≤ t := by norm_num at h5 ⊢; linarith
      have hAg : g + (A - g) = A :=
        Nat.add_sub_of_le (Nat.le_of_lt hgA)
      have hAb : b + (A - b) = A :=
        Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt hbg) (Nat.le_of_lt hgA))
      simp [numericalSignal, arrivals, departures, goodTrace, badTrace,
        numericalTrace, arrivalCount, goodDepartureCount, badDepartureCount,
        step, h5, h3, h2, h1, hAg, hAb]
    · have h3 : (3 / 2 : Time) ≤ t := by linarith
      have h1 : (1 : Time) ≤ t := by linarith
      have hsGood : numericalSignal (goodTrace A g) t = ((A : ℝ), (g : ℝ)) := by
        have hAg : g + (A - g) = A :=
          Nat.add_sub_of_le (Nat.le_of_lt hgA)
        simp [numericalSignal, arrivals, departures, goodTrace, numericalTrace,
          arrivalCount, goodDepartureCount, step, h5, h3, h2, h1,
          hAg]
      have hsBad : numericalSignal (badTrace A b g) t = ((A : ℝ), (b : ℝ)) := by
        have hAg : g + (A - g) = A :=
          Nat.add_sub_of_le (Nat.le_of_lt hgA)
        simp [numericalSignal, arrivals, departures, badTrace, numericalTrace,
          arrivalCount, badDepartureCount, step, h5, h3, h2, h1,
          hAg]
      rw [hsGood, hsBad]
      exact (hagree p hp).symm
  · have h5 : ¬ (5 / 2 : Time) ≤ t := by
      intro h
      norm_num at h ⊢
      linarith
    simp [numericalSignal, arrivals, departures, goodTrace, badTrace,
      numericalTrace, goodDepartureCount, badDepartureCount, step, h2, h5]


end
end STL.UnitCountermodels
