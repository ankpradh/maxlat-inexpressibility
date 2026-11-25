module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.GroupTheory.Coset.Basic
public import STL.Words

/-!
# Dense rational-invariant coding of finite real-timestamped words

The quotient `ℝ ⧸ ℚ` has the cardinality of the continuum. Consequently finite words
with a real parameter can be decoded from real numbers in such a way that
the decoder is invariant under rational translation and every pattern has a
dense set of codes. This is relevant specifically to the unrestricted sets
of delays permitted by `STL.Formula`.
-/

@[expose] public section

namespace STL.DelayCoding

noncomputable section

open Cardinal
open scoped Cardinal

def rationals : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

abbrev Classes := ℝ ⧸ rationals

theorem rationals_card_le : #rationals ≤ ℵ₀ := by
  exact (Cardinal.mk_range_le (f := (Rat.castHom ℝ).toAddMonoidHom)).trans_eq
    Cardinal.mkRat

theorem classes_card : #Classes = 𝔠 := by
  have hprod : #ℝ = #Classes * #rationals := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
      Cardinal.mk_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := rationals))
  have hbound : 𝔠 ≤ max #Classes ℵ₀ := by
    calc
      𝔠 = #Classes * #rationals := Cardinal.mk_real.symm.trans hprod
      _ ≤ #Classes * ℵ₀ := mul_le_mul' le_rfl rationals_card_le
      _ ≤ (max #Classes ℵ₀) * (max #Classes ℵ₀) :=
        mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = max #Classes ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
  apply le_antisymm
  · exact Cardinal.mk_quotient_le.trans_eq Cardinal.mk_real
  · rcases le_max_iff.mp hbound with h | h
    · exact h
    · exact False.elim (not_le_of_gt Cardinal.aleph0_lt_continuum h)

structure Coding (α : Type) where
  decode : ℝ → α
  add_rat : ∀ x (q : ℚ), decode (x + q) = decode x
  surjective : Function.Surjective decode

theorem Coding.eq_of_sub_rat {α : Type} (C : Coding α) {x y : ℝ} {q : ℚ}
    (h : x - y = (q : ℝ)) : C.decode x = C.decode y := by
  have hx : x = y + q := by linarith
  rw [hx, C.add_rat]

theorem Coding.dense_fiber {α : Type} (C : Coding α) (a : α) {l u : ℝ}
    (hlu : l < u) : ∃ x, l < x ∧ x < u ∧ C.decode x = a := by
  obtain ⟨x, hx⟩ := C.surjective a
  obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (show l - x < u - x by linarith)
  exact ⟨x + q, by linarith, by linarith, (C.add_rat x q).trans hx⟩

theorem exists_coding (α : Type) [Nonempty α] (hα : #α ≤ 𝔠) : Nonempty (Coding α) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def α Classes).mp (hα.trans_eq classes_card.symm)
  let f : Classes → α := Function.invFun e
  have hf : Function.Surjective f := (Function.leftInverse_invFun e.injective).surjective
  let C : ℝ → α := fun x => f (QuotientAddGroup.mk x)
  refine ⟨⟨C, ?_, ?_⟩⟩
  · intro x q
    apply congrArg f
    apply QuotientAddGroup.eq.mpr
    refine ⟨-q, ?_⟩
    change ((-q : ℚ) : ℝ) = -(x + (q : ℝ)) + x
    push_cast
    ring
  · intro a
    obtain ⟨z, hz⟩ := hf a
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact ⟨x, hz⟩

abbrev Pattern := STL.Word × ℝ

theorem pattern_card_le : #Pattern ≤ 𝔠 := by
  have he : #Common.Queue.Event ≤ 𝔠 := by
    have hi : Function.Injective (fun e : Common.Queue.Event =>
        decide (e = .arrival)) := by
      intro e e' h
      cases e <;> cases e' <;> simp_all
    exact (Cardinal.mk_le_of_injective hi).trans
      (by simpa using (Cardinal.nat_lt_continuum 2).le)
  have hpair : #(ℝ × Common.Queue.Event) ≤ 𝔠 := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real]
    calc
      𝔠 * #Common.Queue.Event ≤ 𝔠 * 𝔠 := mul_le_mul' le_rfl he
      _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
  have hw : #STL.Word ≤ 𝔠 :=
    (Cardinal.mk_list_le_max _).trans (max_le Cardinal.aleph0_le_continuum hpair)
  simp only [Pattern, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real]
  calc
    #STL.Word * 𝔠 ≤ 𝔠 * 𝔠 := mul_le_mul' hw le_rfl
    _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum

def wordCoding : Coding Pattern := Classical.choice (exists_coding Pattern pattern_card_le)

end

end STL.DelayCoding
