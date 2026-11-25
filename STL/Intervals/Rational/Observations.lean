module

public import STL.Intervals.Rational.Bursts

/-!
# Atomic observations of the four-burst queues

A finite formula assigns a finite Boolean profile to each pair of counts.
Phase labels preserve these profiles before, within, and after every burst,
including the constant tail of the finite word.
-/

@[expose] public section

namespace STL.RationalIntervals

noncomputable section

open Temporal.OrderEF

attribute [local instance] Classical.propDecidable

def observations {Label : Type} (cA cD : ℕ → Label) (N k d : ℕ) (p : Phase) :=
  (cA (progress k 1 p), cA (k + progress (N - k) 2 p),
    cD (progress d 3 p), cD (d + progress (N - d) 4 p))

theorem observations_congr {Label : Type} (cA cD : ℕ → Label) {N r s d : ℕ}
    (hr : r ≤ N) (hs : s ≤ N) (_hd : d ≤ N) (hcut : cA r = cA s)
    {p q : Phase} (h : (phaseModel cA cD N r d).label p =
      (phaseModel cA cD N s d).label q) :
    observations cA cD N r d p = observations cA cD N s d q := by
  rcases p with x | x | x | x | x <;> rcases q with y | y | y | y | y
  all_goals
    simp only [phaseModel, Model.sum, mapLabel, STL.CountBlocks.blockModel,
      Prod.mk.injEq, OfNat.ofNat_ne_zero, zero_ne_one, Nat.reduceEqDiff,
      false_and] at h
  all_goals
    simp_all [observations, progress, phaseIndex, phaseLocal]

theorem twoBurst_congr {Label : Type} (c : ℕ → Label) {N r s cell₁ cell₂ : ℕ}
    (hr : r ≤ N) (hs : s ≤ N) (hc : cell₁ < cell₂) (j₁ j₂ : Fin 5)
    {p q : Phase} (hcut : c r = c s)
    (hearly : c (progress r j₁ p) = c (progress s j₁ q))
    (hlate : c (r + progress (N - r) j₂ p) = c (s + progress (N - s) j₂ q))
    (n : ℕ) :
    c (burstCount r cell₁ j₁ n p + burstCount (N - r) cell₂ j₂ n p) =
    c (burstCount s cell₁ j₁ n q + burstCount (N - s) cell₂ j₂ n q) := by
  by_cases h1 : cell₁ < n
  · by_cases h2 : cell₂ < n
    · simp [burstCount, h1, h2, Nat.add_sub_of_le hr, Nat.add_sub_of_le hs]
    by_cases h2' : n < cell₂
    · simpa [burstCount, h1, h2, h2'] using hcut
    have hn : n = cell₂ := by omega
    subst n
    simpa [burstCount, h1] using hlate
  · have h2 : n < cell₂ := (le_of_not_gt h1).trans_lt hc
    have h2' : ¬ cell₂ < n := by omega
    by_cases h1' : n < cell₁
    · simp [burstCount, h1, h1', h2, h2']
    have hn : n = cell₁ := by omega
    subst n
    simpa [burstCount, h2, h2'] using hearly

abbrev Profile (ps : List Predicate) := Fin ps.length → Bool

def atomProfile (ps : List Predicate) (x : ℝ × ℝ) : Profile ps :=
  fun i => decide (ps.get i x)

def arrivalColor (ps : List Predicate) (n : ℕ) : Profile ps :=
  atomProfile ps ((n : ℝ), 0)

def departureColor (ps : List Predicate) (N n : ℕ) : Profile ps :=
  atomProfile ps ((N : ℝ), (n : ℝ))

theorem atomProfile_agrees {ps : List Predicate} {x y : ℝ × ℝ}
    (h : atomProfile ps x = atomProfile ps y) : AtomsAgree ps x y := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  exact decide_eq_decide.mp (congrFun h i)

theorem phase_label_preserves_atoms {T : ℝ} (hT : 0 < T) (C : Cells)
    (ps : List Predicate) {N r s d : ℕ} (hr : r ≤ N) (hs : s ≤ N) (hd : d ≤ N)
    (hcut : arrivalColor ps r = arrivalColor ps s) {p q : Phase}
    (h : (phaseModel (arrivalColor ps) (departureColor ps N) N r d).label p =
      (phaseModel (arrivalColor ps) (departureColor ps N) N s d).label q) (n : ℕ) :
    AtomsAgree ps (signal (queue T C N r d) (stamp T n p))
      (signal (queue T C N s d) (stamp T n q)) := by
  have ho := observations_congr _ _ hr hs hd hcut h
  have hA := twoBurst_congr (arrivalColor ps) hr hs C.ha 1 2 (p := p) (q := q) hcut
    (congrArg Prod.fst ho) (congrArg (fun x => x.2.1) ho) n
  have hD := twoBurst_congr (departureColor ps N) hd hd C.hd 3 4 (p := p) (q := q) rfl
    (congrArg (fun x => x.2.2.1) ho) (congrArg (fun x => x.2.2.2) ho) n
  by_cases hn : n < C.d₁
  · have hn2 : n < C.d₂ := hn.trans C.hd
    have hD0 (k : ℕ) (z : Phase) : count (queue T C N k d) .departure (stamp T n z) = 0 := by
      rw [count_queue_departure, count_burst_stamp hT, count_burst_stamp hT]
      simp [burstCount, hn, hn2, not_lt_of_ge hn.le, not_lt_of_ge hn2.le]
    apply atomProfile_agrees
    simpa only [arrivalColor, signal, count_queue_arrival, count_burst_stamp hT,
      Nat.cast_add, hD0, Nat.cast_zero] using hA
  · have hA1 : C.a₁ < n := C.ha.trans (C.had.trans_le (le_of_not_gt hn))
    have hA2 : C.a₂ < n := C.had.trans_le (le_of_not_gt hn)
    have hAall (k : ℕ) (hk : k ≤ N) (z : Phase) :
        count (queue T C N k d) .arrival (stamp T n z) = N := by
      rw [count_queue_arrival, count_burst_stamp hT, count_burst_stamp hT]
      simp [burstCount, hA1, hA2, Nat.add_sub_of_le hk]
    apply atomProfile_agrees
    simpa only [departureColor, signal, hAall r hr, hAall s hs,
      count_queue_departure, count_burst_stamp hT, Nat.cast_add] using hD

end

end STL.RationalIntervals
