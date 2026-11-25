module

public import STL.Words

/-!
# Cumulative-count traces and finite-word embeddings

The count-trace model imposes monotonicity, local right stability,
nonnegative event times, and queue validity. Every valid finite word
embeds into this model with its original counts.
-/

@[expose] public section

namespace STL

open Common.Queue

noncomputable section

structure CountTrace where
  count : Event → ℝ → ℕ
  clocks : ∀ e, IsClock (count e)
  beforeZero : ∀ e t, t < 0 → count e t = 0
  queueValid : ∀ t, 0 ≤ t → count .departure t ≤ count .arrival t

def CountTrace.signal (w : CountTrace) (t : ℝ) : ℝ × ℝ :=
  ((w.count .arrival t : ℝ), (w.count .departure t : ℝ))

def CountTrace.maximumLatency (w : CountTrace) (Δ : ℝ) : Prop :=
  ∀ t, 0 ≤ t → w.count .arrival t ≤ w.count .departure (t + Δ)

theorem count_before_zero (w : Word) :
    (∀ q ∈ w, 0 ≤ q.1) → ∀ e t, t < 0 → count w e t = 0 := by
  induction w with
  | nil => intro h e t ht; rfl
  | cons q w ih =>
      intro h e t ht
      have hq := h q (by simp)
      have hhead : ¬ (q.2 = e ∧ q.1 ≤ t) := by
        rintro ⟨he, htime⟩
        linarith
      rw [count_cons, ite_eq_right hhead, zero_add]
      exact ih (fun q' hq' => h q' (List.mem_cons_of_mem q hq')) e t ht

def CountTrace.ofWord (w : Word) (hw : Valid w) : CountTrace where
  count := STL.count w
  clocks := count_isClock w
  beforeZero := count_before_zero w hw.1.1
  queueValid := hw.2

def ExpressesOnCountTraces (convention : UntilConvention) (Δ : ℝ) (φ : Formula) : Prop :=
  ∀ w : CountTrace,
    sat convention w.signal φ 0 ↔ w.maximumLatency Δ

end

end STL
