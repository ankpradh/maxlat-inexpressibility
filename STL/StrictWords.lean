module

public import STL.Words
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Reconstruction of strict words from count parity

Two strict words whose arrival and departure counts have the same parity at
every nonnegative time are equal. No two events of a strict word share a time,
so each parity change marks exactly one event and its label.
-/

@[expose] public section

namespace STL

noncomputable section

open Common.Queue

theorem StrictTimed.tail {q : ℝ × Event} {w : Word}
    (h : StrictTimed (q :: w)) : StrictTimed w := by
  exact ⟨fun q' hq' => h.1 q' (List.mem_cons_of_mem q hq'),
    (List.pairwise_cons.mp h.2).2⟩

theorem count_zero_before {w : Word} {t : ℝ}
    (h : ∀ q ∈ w, t < q.1) (e : Event) : count w e t = 0 := by
  unfold count
  have hf : (w.filter fun q => decide (q.2 = e ∧ q.1 ≤ t)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp only [decide_eq_true_eq, not_and]
    intro _ ht
    exact (not_le_of_gt (h q hq)) ht
  rw [hf]
  rfl

theorem count_head {q : ℝ × Event} {w : Word} (h : StrictTimed (q :: w))
    (e : Event) : count (q :: w) e q.1 = if q.2 = e then 1 else 0 := by
  rw [count_cons, count_zero_before (List.pairwise_cons.mp h.2).1]
  simp

theorem count_zero_before_head {q : ℝ × Event} {w : Word}
    (h : StrictTimed (q :: w)) {t : ℝ} (ht : t < q.1) (e : Event) :
    count (q :: w) e t = 0 := by
  apply count_zero_before _ e
  intro q' hq'
  rcases List.mem_cons.mp hq' with rfl | hq'
  · exact ht
  · exact ht.trans ((List.pairwise_cons.mp h.2).1 q' hq')

/-- Pointwise parity agreement separately for arrivals and departures. -/
def ParitiesAgree (w w' : Word) : Prop :=
  ∀ t, 0 ≤ t → ∀ e, count w e t % 2 = count w' e t % 2

theorem paritiesAgree_symm {w w' : Word} (h : ParitiesAgree w w') :
    ParitiesAgree w' w := fun t ht e => (h t ht e).symm

theorem head_time_le {q q' : ℝ × Event} {w w' : Word}
    (h : StrictTimed (q :: w)) (h' : StrictTimed (q' :: w'))
    (hp : ParitiesAgree (q :: w) (q' :: w')) : q.1 ≤ q'.1 := by
  by_contra hn
  have hlt : q'.1 < q.1 := lt_of_not_ge hn
  have heq := hp q'.1 (h'.1 q' (by simp)) q'.2
  rw [count_zero_before_head h hlt, count_head h'] at heq
  norm_num at heq

theorem paritiesAgree_cons_tail {q : ℝ × Event} {w w' : Word}
    (h : ParitiesAgree (q :: w) (q :: w')) : ParitiesAgree w w' := by
  intro t ht e
  have heq := h t ht e
  simp only [count_cons] at heq
  split_ifs at heq <;> omega

/-- On strict finite words, the two parity signals determine every timestamp
and every event type, including the total number of events. -/
theorem eq_of_paritiesAgree {w w' : Word}
    (hw : StrictTimed w) (hw' : StrictTimed w') (hp : ParitiesAgree w w') :
    w = w' := by
  induction w generalizing w' with
  | nil =>
      cases w' with
      | nil => rfl
      | cons q' w' =>
          have heq := hp q'.1 (hw'.1 q' (by simp)) q'.2
          rw [count_head hw'] at heq
          norm_num [count] at heq
  | cons q w ih =>
      cases w' with
      | nil =>
          have heq := hp q.1 (hw.1 q (by simp)) q.2
          rw [count_head hw] at heq
          norm_num [count] at heq
      | cons q' w' =>
          have ht : q.1 = q'.1 := le_antisymm
            (head_time_le hw hw' hp)
            (head_time_le hw' hw (paritiesAgree_symm hp))
          have he : q.2 = q'.2 := by
            have heq := hp q.1 (hw.1 q (by simp)) q.2
            rw [count_head hw, ht, count_head hw'] at heq
            by_contra hn
            have hn' : q'.2 ≠ q.2 := Ne.symm hn
            simp [hn'] at heq
          have hq : q = q' := Prod.ext ht he
          subst q'
          exact congrArg (List.cons q)
            (ih hw.tail hw'.tail (paritiesAgree_cons_tail hp))

def evenArrival : Predicate := fun x => ⌊x.1⌋₊ % 2 = 0
def evenDeparture : Predicate := fun x => ⌊x.2⌋₊ % 2 = 0

end

end STL
