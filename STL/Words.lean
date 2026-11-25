module

public import STL.Continuous

/-!
# Finite queue words and their cumulative counts

The word, validity, and latency definitions are used by every finite-word STL result.
Strict validity additionally excludes simultaneous occurrences of any two events.
Counts include occurrences at the queried time and keep their final values after the last event.
-/

@[expose] public section

namespace STL

open Common.Queue

noncomputable section

abbrev Word := List (ℝ × Event)

def Timed (w : Word) : Prop :=
  (∀ q ∈ w, 0 ≤ q.1) ∧ w.Pairwise (fun q q' => q.1 ≤ q'.1)

/-- Every pair of successive event positions has strictly increasing time.
This excludes ties between arrivals and departures as well as within either
event type. -/
def StrictTimed (w : Word) : Prop :=
  (∀ q ∈ w, 0 ≤ q.1) ∧ w.Pairwise (fun q q' => q.1 < q'.1)

def count (w : Word) (e : Event) (t : ℝ) : ℕ :=
  (w.filter fun q => decide (q.2 = e ∧ q.1 ≤ t)).length

def signal (w : Word) (t : ℝ) : ℝ × ℝ :=
  ((count w .arrival t : ℝ), (count w .departure t : ℝ))

def Valid (w : Word) : Prop :=
  Timed w ∧ ∀ t, 0 ≤ t → count w .departure t ≤ count w .arrival t

/-- A valid queue word whose event times are globally strict. -/
def StrictValid (w : Word) : Prop := StrictTimed w ∧ Valid w

def MaximumLatency (Δ : ℝ) (w : Word) : Prop :=
  ∀ t, 0 ≤ t → count w .arrival t ≤ count w .departure (t + Δ)

/-- A definition of maximum latency on the strict finite-word domain. -/
def ExpressesOnStrictWords (c : UntilConvention) (Δ : ℝ) (φ : Formula) : Prop :=
  ∀ w : Word, StrictValid w →
    (sat c (signal w) φ 0 ↔ MaximumLatency Δ w)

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


end

end STL
