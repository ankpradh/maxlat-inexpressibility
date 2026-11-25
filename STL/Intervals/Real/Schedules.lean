module

public import STL.Intervals.Real.Templates
public import STL.Intervals.Rational.Placement

/-!
# Schedule coordinates for the interval countermodels

The rational construction is represented by arrival and departure vectors.
Strictness, the event window, and maximum latency become finite comparisons
between these coordinates.
-/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

open STL.WordSchedules STL.RationalIntervals

def OrderedSchedules (a d : Fin N → ℝ) : Prop :=
  StrictMono a ∧ StrictMono d ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ d i) ∧ ∀ i j, a i < d j

def InWindow (Δ : ℝ) (a d : Fin N → ℝ) : Prop := ∀ i, a i < 3 * Δ ∧ d i < 3 * Δ
def Deadlines (Δ : ℝ) (a d : Fin N → ℝ) : Prop := ∀ i, d i ≤ a i + Δ

theorem OrderedSchedules.strictValid {a d : Fin N → ℝ} (h : OrderedSchedules a d) :
    StrictValid (word a d) := by
  have hs := strictTimed_word h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  exact ⟨hs, valid_word hs (fun i => (h.2.2.2.2 i i).le)⟩

theorem orderedSchedules_of_strictTimed {a d : Fin N → ℝ} (h : StrictTimed (word a d)) :
    OrderedSchedules a d := by
  have hp := h.2
  simp only [word, events, List.pairwise_append, List.pairwise_ofFn, List.forall_mem_ofFn_iff] at hp
  refine ⟨hp.1, hp.2.1, ?_, ?_, hp.2.2⟩
  · intro i
    exact h.1 (a i, .arrival) (by simp [word, events])
  · intro i
    exact h.1 (d i, .departure) (by simp [word, events])

theorem OrderedSchedules.latency_iff {a d : Fin N → ℝ} (h : OrderedSchedules a d) (Δ : ℝ) :
    MaximumLatency Δ (word a d) ↔ Deadlines Δ a d := by
  constructor
  · intro hm i
    by_contra hn
    exact not_maximumLatency_word h.1 h.2.1 i (h.2.2.1 i) (lt_of_not_ge hn) hm
  · exact maximumLatency_word

theorem InWindow.events {a d : Fin N → ℝ} {Δ : ℝ} (h : InWindow Δ a d) :
    ∀ q ∈ word a d, q.1 < 3 * Δ := by
  intro q hq
  simp only [word, STL.WordSchedules.events, List.mem_append, List.mem_ofFn] at hq
  rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (h i).1
  · exact (h i).2

theorem InWindow.all_depart {a d : Fin N → ℝ} {Δ : ℝ} (h : InWindow Δ a d) (hΔ : 0 < Δ) :
    EveryArrivalDeparts (word a d) := by
  apply everyArrivalDeparts_of_eventuallyEmpty
  exact eventuallyEmpty_word (by positivity : 0 ≤ 3 * Δ) (fun i => (h i).1.le) (fun i => (h i).2.le)

theorem exists_events_eq {w : Word} {e : Common.Queue.Event}
    (he : ∀ q ∈ w, q.2 = e) (hlen : w.length = N) :
    ∃ a : Fin N → ℝ, events a e = w := by
  subst N
  refine ⟨fun i => (w.get i).1, ?_⟩
  have h : (fun i : Fin w.length => ((w.get i).1, e)) = (fun i => w.get i) := by
    funext i
    apply Prod.ext
    · rfl
    · exact (he _ (List.get_mem _ _)).symm
  simpa only [events, h] using List.ofFn_get w

theorem queue_schedules (T : ℝ) (C : Cells) {N k d : ℕ} (hk : k ≤ N) (hd : d ≤ N) :
    ∃ a b : Fin N → ℝ, word a b = queue T C N k d := by
  let A := burst T C.a₁ 1 k .arrival ++ burst T C.a₂ 2 (N - k) .arrival
  let D := burst T C.d₁ 3 d .departure ++ burst T C.d₂ 4 (N - d) .departure
  have hA : ∀ q ∈ A, q.2 = .arrival := by
    intro q hq
    simp only [A, List.mem_append, burst, events, List.mem_ofFn] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl
  have hD : ∀ q ∈ D, q.2 = .departure := by
    intro q hq
    simp only [D, List.mem_append, burst, events, List.mem_ofFn] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl
  obtain ⟨a, ha⟩ := exists_events_eq hA (show A.length = N by simp [A, burst, events, Nat.add_sub_of_le hk])
  obtain ⟨b, hb⟩ := exists_events_eq hD (show D.length = N by simp [D, burst, events, Nat.add_sub_of_le hd])
  exact ⟨a, b, by simp only [word, ha, hb]; rfl⟩

def CounterSchedules (φ : STL.Formula) (Δ : ℝ) (a d a' d' : Fin N → ℝ) : Prop :=
  OrderedSchedules a d ∧ OrderedSchedules a' d' ∧ InWindow Δ a d ∧ InWindow Δ a' d' ∧
  Deadlines Δ a d ∧ ¬ Deadlines Δ a' d' ∧
  ∀ c : UntilConvention, (sat c (signal (word a d)) φ 0 ↔ sat c (signal (word a' d')) φ 0)

end

end STL.RealIntervals
