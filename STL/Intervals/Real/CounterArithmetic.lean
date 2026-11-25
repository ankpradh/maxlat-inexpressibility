module

public import STL.Intervals.Real.Compile
public import STL.Intervals.Real.Schedules

/-!
# Linear-arithmetic statements for separating schedules

The statement quantifies four schedule vectors and requires valid ordered
words, a common event window, opposite latency values, and agreement on the
STL formula under every until convention. Endpoints remain free parameters.
-/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

open Common.LinearArithmetic

def ordered (a d : Fin N → Term n) : Common.LinearArithmetic.Formula n :=
  .and (.allFinite (fun i => .allFinite (fun j =>
      .implies (.truth n (i < j)) (.lt (a i) (a j)))))
  (.and (.allFinite (fun i => .allFinite (fun j =>
      .implies (.truth n (i < j)) (.lt (d i) (d j)))))
  (.and (.allFinite (fun i => .le (Term.zero n) (a i)))
  (.and (.allFinite (fun i => .le (Term.zero n) (d i)))
    (.allFinite (fun i => .allFinite (fun j => .lt (a i) (d j)))))))

theorem ordered_correct (a d : Fin N → Term n) (v : Fin n → ℝ) :
    (ordered a d).Holds v ↔ OrderedSchedules (fun i => (a i).eval v) (fun i => (d i).eval v) := by
  simp [ordered, Common.LinearArithmetic.Formula.Holds, OrderedSchedules, StrictMono]

def window (Δ : Term n) (a d : Fin N → Term n) : Common.LinearArithmetic.Formula n :=
  .allFinite (fun i => .and (.lt (a i) (Δ.scale 3)) (.lt (d i) (Δ.scale 3)))

theorem window_correct (Δ : Term n) (a d : Fin N → Term n) (v : Fin n → ℝ) :
    (window Δ a d).Holds v ↔ InWindow (Δ.eval v) (fun i => (a i).eval v) (fun i => (d i).eval v) := by
  simp [window, InWindow, Common.LinearArithmetic.Formula.Holds]

def deadlines (Δ : Term n) (a d : Fin N → Term n) : Common.LinearArithmetic.Formula n :=
  .allFinite (fun i => .le (d i) ((a i).add Δ))

theorem deadlines_correct (Δ : Term n) (a d : Fin N → Term n) (v : Fin n → ℝ) :
    (deadlines Δ a d).Holds v ↔ Deadlines (Δ.eval v) (fun i => (a i).eval v) (fun i => (d i).eval v) := by
  simp [deadlines, Deadlines]

def sameTruth (φ : Expr α) (θ : α → Term n) (a d a' d' : Fin N → Term n)
    (c : STL.UntilConvention) : Common.LinearArithmetic.Formula n :=
  .iff (φ.compile c θ a d (Term.zero n)) (φ.compile c θ a' d' (Term.zero n))

def counterBody (φ : Expr α) (θ : α → Term n) (Δ : Term n)
    (a d a' d' : Fin N → Term n) : Common.LinearArithmetic.Formula n :=
  .and (ordered a d) (.and (ordered a' d')
  (.and (window Δ a d) (.and (window Δ a' d')
  (.and (deadlines Δ a d) (.and (.neg (deadlines Δ a' d'))
  (.and (sameTruth φ θ a d a' d' .strict)
    (.and (sameTruth φ θ a d a' d' .halfOpen) (sameTruth φ θ a d a' d' .closed))))))))

theorem counterBody_correct (φ : Expr α) (θ : α → Term n) (Δ : Term n)
    (a d a' d' : Fin N → Term n) (v : Fin n → ℝ) :
    (counterBody φ θ Δ a d a' d').Holds v ↔
      CounterSchedules (φ.toFormula (fun i => (θ i).eval v)) (Δ.eval v)
        (fun i => (a i).eval v) (fun i => (d i).eval v)
        (fun i => (a' i).eval v) (fun i => (d' i).eval v) := by
  simp only [counterBody, Common.LinearArithmetic.Formula.Holds, ordered_correct, window_correct,
    deadlines_correct, sameTruth, Common.LinearArithmetic.Formula.holds_iff, Expr.compile_correct,
    Term.eval_zero, CounterSchedules]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, hs, hh, hc⟩
    exact ⟨h1, h2, h3, h4, h5, h6, fun c => by cases c; exact hs; exact hh; exact hc⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h .strict, h .halfOpen, h .closed⟩

def scheduleIndex (j : Fin 4) (i : Fin N) : Fin (4 * N) := finProdFinEquiv (j, i)
def packSchedules (a : Fin 4 → Fin N → ℝ) : Fin (4 * N) → ℝ :=
  fun i => let p := (finProdFinEquiv : Fin 4 × Fin N ≃ Fin (4 * N)).symm i; a p.1 p.2

@[simp] theorem packSchedules_index (a : Fin 4 → Fin N → ℝ) (j : Fin 4) (i : Fin N) :
    packSchedules a (scheduleIndex j i) = a j i := by simp [packSchedules, scheduleIndex]

def scheduleTerms (n N : ℕ) (j : Fin 4) (i : Fin N) : Term ((n + 1) + 4 * N) :=
  .var (headIndex (scheduleIndex j i))

def endpointTerms (n N : ℕ) (i : Fin n) : Term ((n + 1) + 4 * N) := .var (tailIndex i.succ)
def deltaTerm (n N : ℕ) : Term ((n + 1) + 4 * N) := .var (tailIndex (0 : Fin (n + 1)))

def parameterCondition (n : ℕ) : Common.LinearArithmetic.Formula (n + 1) :=
  .and (.allFinite (fun i : Fin n => .le (Term.zero _) (Term.var i.succ)))
    (.lt (Term.zero _) (Term.var 0))

def counterStatement (φ : Expr (Fin n)) (N : ℕ) : Common.LinearArithmetic.Formula (n + 1) :=
  .implies (parameterCondition n)
    (.exN (4 * N) (counterBody φ (endpointTerms n N) (deltaTerm n N)
      (scheduleTerms n N 0) (scheduleTerms n N 1) (scheduleTerms n N 2) (scheduleTerms n N 3)))

theorem counterStatement_correct (φ : Expr (Fin n)) (N : ℕ) (v : Fin (n + 1) → ℝ) :
    (counterStatement φ N).Holds v ↔
      ((∀ i : Fin n, 0 ≤ v i.succ) → 0 < v 0 →
        ∃ a d a' d' : Fin N → ℝ,
          CounterSchedules (φ.toFormula (fun i => v i.succ)) (v 0) a d a' d') := by
  simp only [counterStatement, Common.LinearArithmetic.Formula.holds_implies, parameterCondition,
    Common.LinearArithmetic.Formula.Holds, Common.LinearArithmetic.Formula.holds_allFinite,
    Common.LinearArithmetic.Formula.holds_le, Common.LinearArithmetic.Formula.holds_lt, Term.eval_zero,
    Term.eval_var, Common.LinearArithmetic.Formula.holds_exN, counterBody_correct,
    endpointTerms, deltaTerm, scheduleTerms, Term.eval_var, prepend_tail, prepend_head, and_imp]
  constructor
  · intro h hθ hΔ
    obtain ⟨w, hw⟩ := h hθ hΔ
    exact ⟨fun i => w (scheduleIndex 0 i), fun i => w (scheduleIndex 1 i),
      fun i => w (scheduleIndex 2 i), fun i => w (scheduleIndex 3 i), hw⟩
  · intro h hθ hΔ
    obtain ⟨a, d, a', d', hw⟩ := h hθ hΔ
    refine ⟨packSchedules ![a, d, a', d'], ?_⟩
    simpa [packSchedules_index, Matrix.vecHead, Matrix.vecTail] using hw

end

end STL.RealIntervals
