module

public import STL.Intervals.Basic
public import STL.Intervals.Real.Templates

/-!
# Finite endpoint templates for admissible formulas

Every admissible formula is represented by a finite template and a vector of
nonnegative endpoint values. The arithmetic-transfer proof varies this vector.
-/

@[expose] public section

namespace STL.RealIntervals

noncomputable section

theorem RealSet.exists_delay {I : Set ℝ} (h : RealSet I) :
    ∃ J : Delay ℝ, J.toSet id = I ∧ ∀ a ∈ J.params, 0 ≤ a := by
  induction h with
  | lt a ha => exact ⟨.lt a, rfl, by simpa [Delay.params]⟩
  | eq a ha => exact ⟨.eq a, rfl, by simpa [Delay.params]⟩
  | compl h ih =>
      obtain ⟨J, hJ, ha⟩ := ih
      exact ⟨.compl J, by simp only [Delay.toSet, hJ], ha⟩
  | inter h h' ih ih' =>
      obtain ⟨J, hJ, ha⟩ := ih
      obtain ⟨K, hK, hb⟩ := ih'
      refine ⟨.inter J K, by simp only [Delay.toSet, hJ, hK], ?_⟩
      intro a ha'
      rcases List.mem_append.mp ha' with ha' | ha'
      · exact ha a ha'
      · exact hb a ha'

theorem exists_expr (φ : STL.Formula) (h : UsesIntervals φ) :
    ∃ F : Expr ℝ, F.toFormula id = φ ∧ ∀ a ∈ F.params, 0 ≤ a := by
  induction φ with
  | atom p => exact ⟨.atom p, rfl, by simp [Expr.params]⟩
  | top => exact ⟨.top, rfl, by simp [Expr.params]⟩
  | neg φ ih =>
      obtain ⟨F, hF, ha⟩ := ih h
      exact ⟨.neg F, by simp only [Expr.toFormula, hF], ha⟩
  | and φ ψ ih ih' =>
      obtain ⟨F, hF, ha⟩ := ih (fun I hI => h I (by simp [STL.Formula.delays, hI]))
      obtain ⟨G, hG, hb⟩ := ih' (fun I hI => h I (by simp [STL.Formula.delays, hI]))
      refine ⟨.and F G, by simp only [Expr.toFormula, hF, hG], ?_⟩
      intro a hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ha a hm
      · exact hb a hm
  | «until» I φ ψ ih ih' =>
      obtain ⟨J, hJ, hj⟩ := (h I (by simp [STL.Formula.delays])).exists_delay
      obtain ⟨F, hF, ha⟩ := ih (fun I hI => h I (by simp [STL.Formula.delays, hI]))
      obtain ⟨G, hG, hb⟩ := ih' (fun I hI => h I (by simp [STL.Formula.delays, hI]))
      refine ⟨.until J F G, by simp only [Expr.toFormula, hJ, hF, hG], ?_⟩
      intro a hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hj a hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact ha a hm
        · exact hb a hm

def indexOfMem (xs : List α) (a : α) (h : a ∈ xs) : Fin xs.length :=
  Classical.choose (List.mem_iff_get.mp h)

theorem get_indexOfMem (xs : List α) (a : α) (h : a ∈ xs) :
    xs.get (indexOfMem xs a h) = a := Classical.choose_spec (List.mem_iff_get.mp h)

theorem finite_template (φ : STL.Formula) (h : UsesIntervals φ) :
    ∃ n : ℕ, ∃ F : Expr (Fin n), ∃ θ : Fin n → ℝ,
      (∀ i, 0 ≤ θ i) ∧ F.toFormula θ = φ := by
  classical
  obtain ⟨F, hF, ha⟩ := exists_expr φ h
  let θ : Fin (F.params.length + 1) → ℝ := Fin.cons 0 (fun i => F.params.get i)
  let f : ℝ → Fin (F.params.length + 1) := fun a =>
    if h : a ∈ F.params then (indexOfMem F.params a h).succ else 0
  have hθ : ∀ i, 0 ≤ θ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp [θ]
    | succ i => exact ha _ (List.get_mem _ _)
  have hf : ∀ a ∈ F.params, θ (f a) = id a := by
    intro a hm
    simp only [f, dite_eq_left hm, θ, Fin.cons_succ, get_indexOfMem, id_eq]
  exact ⟨_, F.map f, θ, hθ, (F.toFormula_map_congr f θ id hf).trans hF⟩

end

end STL.RealIntervals
