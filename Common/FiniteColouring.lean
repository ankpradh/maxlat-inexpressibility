module

public import Mathlib.Data.List.Basic
public import Common.Queue
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Push

/-!
# Finite colouring of numerical signal values
-/

@[expose] public section

namespace Common.FiniteColouring

theorem length_filter_partition {α : Type} (test : α → Bool) :
    ∀ xs : List α,
      (xs.filter test).length + (xs.filter fun x => !(test x)).length = xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases h : test x <;> simp [List.filter, h] <;> omega

theorem nodup_filter {α : Type} (test : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter test).Nodup := by
  intro xs h
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.nodup_cons] at h
      cases hx : test x <;> simp [List.filter, hx, ih h.2, h.1]

theorem homogeneous_pair {α : Type} (ps : List (α → Prop)) :
    ∀ xs : List α, xs.Nodup → 2 ^ ps.length < xs.length →
      ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ ∀ p, p ∈ ps → (p x ↔ p y) := by
  classical
  induction ps with
  | nil =>
      intro xs hnodup hlen
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
          cases xs with
          | nil => simp at hlen
          | cons y ys =>
              have hxy : x ≠ y := by
                simp only [List.nodup_cons] at hnodup
                intro h
                apply hnodup.1
                simp [h]
              exact ⟨x, by simp, y, by simp, hxy, by simp⟩
  | cons p ps ih =>
      intro xs hnodup hlen
      let yes := xs.filter fun x => decide (p x)
      let no := xs.filter fun x => !(decide (p x))
      have hpart : yes.length + no.length = xs.length := by
        exact length_filter_partition (fun x => decide (p x)) xs
      have hlarge : 2 ^ ps.length < yes.length ∨ 2 ^ ps.length < no.length := by
        by_contra h
        push Not at h
        have hp : 2 ^ (ps.length + 1) = 2 ^ ps.length + 2 ^ ps.length := by
          rw [pow_succ]
          omega
        simp only [List.length_cons] at hlen
        omega
      rcases hlarge with hy | hn
      · obtain ⟨x, hx, y, hy', hxy, htail⟩ :=
          ih yes (nodup_filter _ hnodup) hy
        have hxdata : x ∈ xs ∧ p x := by simpa [yes] using hx
        have hydata : y ∈ xs ∧ p y := by simpa [yes] using hy'
        refine ⟨x, hxdata.1, y, hydata.1, hxy, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with hq | hq
        · rw [hq]
          exact iff_of_true hxdata.2 hydata.2
        · exact htail q hq
      · obtain ⟨x, hx, y, hy', hxy, htail⟩ :=
          ih no (nodup_filter _ hnodup) hn
        have hxdata : x ∈ xs ∧ ¬ p x := by simpa [no] using hx
        have hydata : y ∈ xs ∧ ¬ p y := by simpa [no] using hy'
        refine ⟨x, hxdata.1, y, hydata.1, hxy, ?_⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with hq | hq
        · rw [hq]
          exact iff_of_false hxdata.2 hydata.2
        · exact htail q hq


end Common.FiniteColouring
