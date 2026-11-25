module

public import STL.Words
public import Common.QueueSchedules

/-!
# Strict finite queues from arrival and departure schedules

`word a d` lists the arrivals at the times `a` followed by the departures at
the times `d` with counts being the schedule counts of `a` and `d`, and
validity, strictness, latency, and eventual emptiness follow from conditions
on the two schedules.
-/

@[expose] public section

namespace STL.WordSchedules

noncomputable section

open Common.Queue
open Common.QueueSchedules (scheduleCount)

def events {n : ℕ} (f : Fin n → ℝ) (e : Event) : Word :=
  List.ofFn fun i => (f i, e)

def word {n : ℕ} (a d : Fin n → ℝ) : Word :=
  events a .arrival ++ events d .departure

theorem length_filter_finRange {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ((List.finRange n).filter fun i => decide (p i)).length =
      (Finset.univ.filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

@[simp] theorem count_events {n : ℕ} (f : Fin n → ℝ) (e e' : Event) (t : ℝ) :
    count (events f e') e t = if e' = e then scheduleCount f t else 0 := by
  by_cases he : e' = e
  · subst e'
    simpa [count, events, List.ofFn_eq_map, List.filter_map, Function.comp_def,
      scheduleCount] using length_filter_finRange (fun i => f i ≤ t)
  · simp [count, events, List.ofFn_eq_map, List.filter_map, Function.comp_def, he]

@[simp] theorem count_word_arrival {n : ℕ} (a d : Fin n → ℝ) (t : ℝ) :
    count (word a d) .arrival t = scheduleCount a t := by simp [word]

@[simp] theorem count_word_departure {n : ℕ} (a d : Fin n → ℝ) (t : ℝ) :
    count (word a d) .departure t = scheduleCount d t := by simp [word]

theorem strictTimed_word {n : ℕ} {a d : Fin n → ℝ}
    (ha : StrictMono a) (hd : StrictMono d)
    (ha0 : ∀ i, 0 ≤ a i) (hd0 : ∀ i, 0 ≤ d i)
    (hcross : ∀ i j, a i < d j) : StrictTimed (word a d) := by
  constructor
  · intro q hq
    simp only [word, events, List.mem_append, List.mem_ofFn] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ha0 i
    · exact hd0 i
  · simp only [word, events, List.pairwise_append, List.pairwise_ofFn,
      List.forall_mem_ofFn_iff]
    exact ⟨ha, hd, hcross⟩

theorem valid_word {n : ℕ} {a d : Fin n → ℝ}
    (ht : StrictTimed (word a d)) (hc : ∀ i, a i ≤ d i) : Valid (word a d) := by
  refine ⟨⟨ht.1, ht.2.imp fun h => h.le⟩, ?_⟩
  intro t _
  simp only [count_word_arrival, count_word_departure, scheduleCount]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hc i).trans hi

theorem maximumLatency_word {n : ℕ} {a d : Fin n → ℝ} {Δ : ℝ}
    (h : ∀ i, d i ≤ a i + Δ) : MaximumLatency Δ (word a d) := by
  intro t _
  simp only [count_word_arrival, count_word_departure]
  exact Common.QueueSchedules.deadlineBound_implies_count_bound h

theorem not_maximumLatency_word {n : ℕ} {a d : Fin n → ℝ} {Δ : ℝ}
    (ha : StrictMono a) (hd : StrictMono d) (i : Fin n) (ha0 : 0 ≤ a i)
    (hlate : a i + Δ < d i) : ¬ MaximumLatency Δ (word a d) := by
  intro h
  have hb := h (a i) ha0
  simp only [count_word_arrival, count_word_departure] at hb
  have hA := Common.QueueSchedules.arrival_count_at_index ha i
  have hD := Common.QueueSchedules.departure_count_before_index hd i hlate
  omega

theorem eventuallyEmpty_word {n : ℕ} {a d : Fin n → ℝ} {H : ℝ}
    (hH : 0 ≤ H) (ha : ∀ i, a i ≤ H) (hd : ∀ i, d i ≤ H) :
    EventuallyEmpty (word a d) := by
  refine ⟨H, hH, ?_⟩
  intro t ht
  simp only [count_word_arrival, count_word_departure, scheduleCount]
  have hA : (Finset.univ.filter fun i => a i ≤ t) = Finset.univ := by
    ext i
    simp [(ha i).trans ht]
  have hD : (Finset.univ.filter fun i => d i ≤ t) = Finset.univ := by
    ext i
    simp [(hd i).trans ht]
  rw [hA, hD]

end

end STL.WordSchedules
