module

public import STL.Countermodels

/-!
# Separation on complete cumulative-count signals

The model class includes unbounded nonnegative time and does not bound the
number of events. Counts are natural-valued, monotone, and locally constant
immediately to the right. They vanish before time zero, and departures
never exceed arrivals.

Every valid finite timestamped queue embeds into this class with its actual
cumulative counts. Thus the countermodels exclude a formula on the whole
class, independently of whether other models have finitely or infinitely
many events.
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

theorem no_STL_defines_maximumLatency_on_count_traces
    (convention : UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ExpressesOnCountTraces convention Δ φ := by
  rintro ⟨φ, hφ⟩
  apply no_STL_defines_maximumLatency convention Δ hΔ
  refine ⟨φ, ?_⟩
  intro w hw
  exact hφ (CountTrace.ofWord w hw)

theorem no_pointwise_transformation_defines_maximumLatency_on_count_traces
    (g : (ℝ × ℝ) → ℝ × ℝ) (convention : UntilConvention) (Δ : ℝ) (hΔ : 0 < Δ) :
    ¬ ∃ φ, ∀ w : CountTrace,
      sat convention (fun t => g (w.signal t)) φ 0 ↔ w.maximumLatency Δ := by
  rintro ⟨φ, hφ⟩
  apply no_pointwise_transformation_defines_maximumLatency g convention Δ hΔ
  refine ⟨φ, ?_⟩
  intro w hw
  exact hφ (CountTrace.ofWord w hw)

end

end STL
