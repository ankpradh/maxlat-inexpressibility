module

public import STL.Intervals.Real.Templates
public import STL.WordSchedules

/-! On a fixed finite word shape, the continuous-time semantics `STL.sat`
is a formula of rational linear arithmetic in endpoints and timestamps. -/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

open Common.LinearArithmetic

attribute [local instance] Classical.propDecidable

def countPattern (S : Finset (Fin N)) (a : Fin N → Term n) (t : Term n) :
    Common.LinearArithmetic.Formula n :=
  .allFinite (fun i => if i ∈ S then .le (a i) t else .neg (.le (a i) t))

theorem countPattern_correct (S : Finset (Fin N)) (a : Fin N → Term n) (t : Term n)
    (v : Fin n → ℝ) : (countPattern S a t).Holds v ↔
      S = Finset.univ.filter (fun i => (a i).eval v ≤ t.eval v) := by
  simp only [countPattern, Common.LinearArithmetic.Formula.holds_allFinite]
  constructor
  · intro h
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S
    · simpa [hi] using h i
    · simpa [hi, Common.LinearArithmetic.Formula.Holds] using h i
  · intro h i
    have hi : i ∈ S ↔ (a i).eval v ≤ t.eval v := by rw [h]; simp
    by_cases hmem : i ∈ S
    · simp only [hmem, ite_true, Common.LinearArithmetic.Formula.holds_le]
      exact hi.mp hmem
    · simp only [hmem, ite_false, Common.LinearArithmetic.Formula.Holds, Common.LinearArithmetic.Formula.holds_le]
      exact fun hle => hmem (hi.mpr hle)

def atomAt (p : STL.Predicate) (a d : Fin N → Term n) (t : Term n) :
    Common.LinearArithmetic.Formula n :=
  .anyFinite (fun S : Finset (Fin N) => .anyFinite (fun U : Finset (Fin N) =>
    .and (countPattern S a t) (.and (countPattern U d t)
      (.truth n (p ((S.card : ℝ), (U.card : ℝ)))))))

theorem atomAt_correct (p : STL.Predicate) (a d : Fin N → Term n) (t : Term n)
    (v : Fin n → ℝ) : (atomAt p a d t).Holds v ↔
      p (STL.signal (STL.WordSchedules.word (fun i => (a i).eval v)
        (fun i => (d i).eval v)) (t.eval v)) := by
  simp only [atomAt, Common.LinearArithmetic.Formula.holds_anyFinite, Common.LinearArithmetic.Formula.Holds,
    countPattern_correct, Common.LinearArithmetic.Formula.holds_truth]
  simp only [STL.signal, STL.WordSchedules.count_word_arrival,
    STL.WordSchedules.count_word_departure, Common.QueueSchedules.scheduleCount]
  simp

def witness (c : STL.UntilConvention) (t u : Term n) : Common.LinearArithmetic.Formula n :=
  match c with
  | .strict => .lt t u
  | .halfOpen | .closed => .le t u

def middle (c : STL.UntilConvention) (t u v : Term n) : Common.LinearArithmetic.Formula n :=
  match c with
  | .strict => .and (.lt t v) (.lt v u)
  | .halfOpen => .and (.le t v) (.lt v u)
  | .closed => .and (.le t v) (.le v u)

@[simp] theorem witness_correct (c : STL.UntilConvention) (t u : Term n) (v : Fin n → ℝ) :
    (witness c t u).Holds v ↔ STL.witnessOrder c (t.eval v) (u.eval v) := by
  cases c <;> simp [witness, STL.witnessOrder]

@[simp] theorem middle_correct (c : STL.UntilConvention) (t u z : Term n) (v : Fin n → ℝ) :
    (middle c t u z).Holds v ↔ STL.intermediate c (t.eval v) (u.eval v) (z.eval v) := by
  cases c <;> simp [middle, Common.LinearArithmetic.Formula.Holds, STL.intermediate]

def Expr.compile (c : STL.UntilConvention) (θ : α → Term n)
    (a d : Fin N → Term n) (t : Term n) : Expr α → Common.LinearArithmetic.Formula n
  | .atom p => atomAt p a d t
  | .top => .top n
  | .neg φ => .neg (φ.compile c θ a d t)
  | .and φ ψ => .and (φ.compile c θ a d t) (ψ.compile c θ a d t)
  | .until I φ ψ => .ex (
      .and (.le (Term.zero _) (Term.var 0))
      (.and (witness c t.lift (Term.var 0))
      (.and (I.compile (fun i => (θ i).lift) ((Term.var 0).sub t.lift))
      (.and (ψ.compile c (fun i => (θ i).lift) (fun i => (a i).lift)
        (fun i => (d i).lift) (Term.var 0))
      (.all (.implies
        (.and (.le (Term.zero _) (Term.var 0))
          (middle c t.lift.lift (Term.var (1 : Fin (n + 2))) (Term.var 0)))
        (φ.compile c (fun i => (θ i).lift.lift) (fun i => (a i).lift.lift)
          (fun i => (d i).lift.lift) (Term.var 0))))))))

theorem Expr.compile_correct (φ : Expr α) (c : STL.UntilConvention)
    (θ : α → Term n) (a d : Fin N → Term n) (t : Term n) (v : Fin n → ℝ) :
    (φ.compile c θ a d t).Holds v ↔
      STL.sat c (STL.signal (STL.WordSchedules.word
        (fun i => (a i).eval v) (fun i => (d i).eval v)))
        (φ.toFormula (fun i => (θ i).eval v)) (t.eval v) := by
  induction φ generalizing n with
  | atom p => exact atomAt_correct p a d t v
  | top => simp [compile, Common.LinearArithmetic.Formula.holds_top, STL.sat, toFormula]
  | neg φ ih => exact not_congr (ih θ a d t v)
  | and φ ψ ih ih' => exact and_congr (ih θ a d t v) (ih' θ a d t v)
  | «until» I φ ψ ih ih' =>
      simp only [compile, Common.LinearArithmetic.Formula.Holds, Common.LinearArithmetic.Formula.holds_le,
        Common.LinearArithmetic.Formula.holds_all, Common.LinearArithmetic.Formula.holds_implies,
        witness_correct, middle_correct, Delay.compile_correct, ih, ih', Term.eval_zero,
        Term.eval_var, Term.eval_lift, Term.eval_sub, Fin.cons_zero,
        toFormula, STL.sat]
      simp only [Fin.cons_one, Fin.cons_zero, and_imp]

end

end STL.RealIntervals
