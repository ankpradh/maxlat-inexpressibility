module

public import TPTL.Semantics
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Dense completion of a finite event block

The event positions of a block are separated by open, densely ordered gaps.
This is the order component needed when the continuous MTL game is allowed to
choose times that carry no event.
-/

@[expose] public section

namespace Temporal.DenseBlock

noncomputable section

/-- A point in the dense completion of a block.  `event i` is the `i`-th
event.  `gap k x` lies in the open gap after exactly `k` events; the real
coordinate supplies the order inside that gap. -/
inductive Point (len : Nat) where
  | event (i : Fin len)
  | gap (k : Fin (len + 1)) (x : ℝ)
  deriving DecidableEq

namespace Point

def before : Point len → Point len → Prop
  | .event i, .event j => i.val < j.val
  | .event i, .gap k _ => i.val < k.val
  | .gap k _, .event i => k.val ≤ i.val
  | .gap k x, .gap l y => k.val < l.val ∨ (k = l ∧ x < y)

theorem before_irrefl (p : Point len) : ¬ before p p := by
  cases p with
  | event i => simp [before]
  | gap k x => simp [before]

theorem before_trans {p q r : Point len} :
    before p q → before q r → before p r := by
  intro hpq hqr
  cases p with
  | event i =>
      cases q with
      | event j =>
          cases r with
          | event k => simpa [before] using Nat.lt_trans hpq hqr
          | gap k z => simp only [before] at hpq hqr ⊢; omega
      | gap j y =>
          cases r with
          | event k => simp only [before] at hpq hqr ⊢; omega
          | gap k z =>
              simp only [before] at hpq hqr ⊢
              rcases hqr with hjk | ⟨hjk, _⟩
              · omega
              · have := congrArg Fin.val hjk; omega
  | gap i x =>
      cases q with
      | event j =>
          cases r with
          | event k => simp only [before] at hpq hqr ⊢; omega
          | gap k z => simp only [before] at hpq hqr ⊢; exact Or.inl (by omega)
      | gap j y =>
          cases r with
          | event k =>
              simp only [before] at hpq hqr ⊢
              rcases hpq with hij | ⟨hij, _⟩
              · omega
              · have := congrArg Fin.val hij; omega
          | gap k z =>
              simp only [before] at hpq hqr ⊢
              rcases hpq with hij | ⟨hij, hxy⟩ <;>
                rcases hqr with hjk | ⟨hjk, hyz⟩
              · exact Or.inl (Nat.lt_trans hij hjk)
              · exact Or.inl (by have := congrArg Fin.val hjk; omega)
              · exact Or.inl (by have := congrArg Fin.val hij; omega)
              · have hik : i = k := hij.trans hjk
                exact Or.inr ⟨hik, hxy.trans hyz⟩

theorem before_total_of_ne {p q : Point len} (hne : p ≠ q) :
    before p q ∨ before q p := by
  cases p with
  | event i =>
      cases q with
      | event j =>
          have hij : i.val ≠ j.val := by
            intro h
            apply hne
            exact congrArg Point.event (Fin.ext h)
          rcases lt_or_gt_of_ne hij with h | h
          · exact Or.inl h
          · exact Or.inr h
      | gap k y =>
          by_cases h : i.val < k.val
          · exact Or.inl h
          · exact Or.inr (Nat.le_of_not_gt h)
  | gap k x =>
      cases q with
      | event j =>
          by_cases h : k.val ≤ j.val
          · exact Or.inl h
          · exact Or.inr (Nat.lt_of_not_ge h)
      | gap l y =>
          by_cases hkl : k = l
          · subst l
            have hxy : x ≠ y := by
              intro h
              exact hne (congrArg (Point.gap k) h)
            rcases lt_or_gt_of_ne hxy with h | h
            · exact Or.inl (Or.inr ⟨rfl, h⟩)
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
          · rcases lt_or_gt_of_ne (fun h => hkl (Fin.ext h)) with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)


end Point
end
end Temporal.DenseBlock
