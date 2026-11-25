module

public import TPTL.BlockScale
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Finite Ehrenfeucht--Fraisse signatures for labelled linear orders

The construction is independent of discreteness.  A domain may contain a
dense set of unlabelled points and finitely many labelled event points.
-/

@[expose] public section

namespace Temporal.OrderEF

universe u v w

attribute [local instance] Classical.propDecidable

/-- A labelled strict order. -/
structure Model (Label : Type u) (α : Type v) where
  label : α → Label
  before : α → α → Prop

/-- Two tuples selected in two structures. -/
@[ext] structure Position (ι : Type w) (α : Type v) (β : Type*) where
  left : ι → α
  right : ι → β

namespace Position

def extend (P : Position ι α β) (a : α) (b : β) :
    Position (Option ι) α β where
  left
    | none => a
    | some i => P.left i
  right
    | none => b
    | some i => P.right i

@[simp] theorem extend_left_none (P : Position ι α β) (a : α) (b : β) :
    (P.extend a b).left none = a := rfl

@[simp] theorem extend_right_none (P : Position ι α β) (a : α) (b : β) :
    (P.extend a b).right none = b := rfl

@[simp] theorem extend_left_some (P : Position ι α β) (a : α) (b : β) (i : ι) :
    (P.extend a b).left (some i) = P.left i := rfl

@[simp] theorem extend_right_some (P : Position ι α β) (a : α) (b : β) (i : ι) :
    (P.extend a b).right (some i) = P.right i := rfl

def reindex (P : Position ι α β) (e : ι' ≃ ι) : Position ι' α β where
  left i := P.left (e i)
  right i := P.right (e i)

@[simp] theorem reindex_left (P : Position ι α β) (e : ι' ≃ ι) (i : ι') :
    (P.reindex e).left i = P.left (e i) := rfl

@[simp] theorem reindex_right (P : Position ι α β) (e : ι' ≃ ι) (i : ι') :
    (P.reindex e).right i = P.right (e i) := rfl

def map (P : Position ι α β) (f : α → α') (g : β → β') :
    Position ι α' β' where
  left i := f (P.left i)
  right i := g (P.right i)

@[simp] theorem map_left (P : Position ι α β) (f : α → α')
    (g : β → β') (i : ι) : (P.map f g).left i = f (P.left i) := rfl

@[simp] theorem map_right (P : Position ι α β) (f : α → α')
    (g : β → β') (i : ι) : (P.map f g).right i = g (P.right i) := rfl

end Position

structure PartialIso (M : Model Label α) (N : Model Label β)
    (P : Position ι α β) : Prop where
  label : ∀ i, M.label (P.left i) = N.label (P.right i)
  order : ∀ i j, M.before (P.left i) (P.left j) ↔
    N.before (P.right i) (P.right j)

def EF (M : Model Label α) (N : Model Label β) :
    (q : ℕ) → {ι : Type w} → Position ι α β → Prop
  | 0, _, P => PartialIso M N P
  | q + 1, _, P =>
      PartialIso M N P ∧
      (∀ a : α, ∃ b : β, EF M N q (P.extend a b)) ∧
      (∀ b : β, ∃ a : α, EF M N q (P.extend a b))

theorem EF.partialIso {M : Model Label α} {N : Model Label β}
    {q : ℕ} {P : Position ι α β} (h : EF M N q P) :
    PartialIso M N P := by
  cases q with
  | zero => exact h
  | succ q => exact h.1

theorem PartialIso.reindex {M : Model Label α} {N : Model Label β}
    {P : Position ι α β} (h : PartialIso M N P) (e : ι' ≃ ι) :
    PartialIso M N (P.reindex e) := by
  exact ⟨fun i => h.label (e i), fun i j => h.order (e i) (e j)⟩

def optionEquiv (e : ι' ≃ ι) : Option ι' ≃ Option ι where
  toFun
    | none => none
    | some i => some (e i)
  invFun
    | none => none
    | some i => some (e.symm i)
  left_inv i := by cases i <;> simp
  right_inv i := by cases i <;> simp

theorem EF.reindex {M : Model Label α} {N : Model Label β}
    {q : ℕ} {P : Position ι α β} (h : EF M N q P) (e : ι' ≃ ι) :
    EF M N q (P.reindex e) := by
  induction q generalizing ι ι' with
  | zero => exact PartialIso.reindex h e
  | succ q ih =>
      refine ⟨h.1.reindex e, ?_, ?_⟩
      · intro a
        obtain ⟨b, hab⟩ := h.2.1 a
        refine ⟨b, ?_⟩
        have hr := ih hab (optionEquiv e)
        convert hr using 1 <;> ext i <;> cases i <;> rfl
      · intro b
        obtain ⟨a, hab⟩ := h.2.2 b
        refine ⟨a, ?_⟩
        have hr := ih hab (optionEquiv e)
        convert hr using 1 <;> ext i <;> cases i <;> rfl

theorem EF.weaken {M : Model Label α} {N : Model Label β}
    {q r : ℕ} {P : Position ι α β} (h : EF M N q P) (hrq : r ≤ q) :
    EF M N r P := by
  induction r generalizing q ι with
  | zero => exact h.partialIso
  | succ r ih =>
      cases q with
      | zero => omega
      | succ q =>
          refine ⟨h.1, ?_, ?_⟩
          · intro a
            obtain ⟨b, hab⟩ := h.2.1 a
            exact ⟨b, ih hab (by omega)⟩
          · intro b
            obtain ⟨a, hab⟩ := h.2.2 b
            exact ⟨a, ih hab (by omega)⟩

def Model.sum (M : Model Label α) (R : Model Label γ) :
    Model Label (Sum α γ) where
  label
    | .inl a => M.label a
    | .inr c => R.label c
  before
    | .inl a, .inl b => M.before a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr c, .inr d => R.before c d

structure ModelIso (M : Model Label α) (N : Model Label β) where
  equiv : α ≃ β
  label : ∀ a, N.label (equiv a) = M.label a
  order : ∀ a b, N.before (equiv a) (equiv b) ↔ M.before a b

theorem PartialIso.map {M : Model Label α} {N : Model Label β}
    {M' : Model Label α'} {N' : Model Label β'}
    {P : Position ι α β} (h : PartialIso M N P)
    (eM : ModelIso M M') (eN : ModelIso N N') :
    PartialIso M' N' (P.map eM.equiv eN.equiv) := by
  constructor
  · intro i
    change M'.label (eM.equiv (P.left i)) =
      N'.label (eN.equiv (P.right i))
    rw [eM.label, eN.label]
    exact h.label i
  · intro i j
    change
      (M'.before (eM.equiv (P.left i)) (eM.equiv (P.left j)) ↔
        N'.before (eN.equiv (P.right i)) (eN.equiv (P.right j)))
    rw [eM.order, eN.order]
    exact h.order i j

theorem EF.map {M : Model Label α} {N : Model Label β}
    {M' : Model Label α'} {N' : Model Label β'}
    {q : ℕ} {P : Position ι α β} (h : EF M N q P)
    (eM : ModelIso M M') (eN : ModelIso N N') :
    EF M' N' q (P.map eM.equiv eN.equiv) := by
  induction q generalizing ι with
  | zero => exact PartialIso.map h eM eN
  | succ q ih =>
      refine ⟨PartialIso.map h.1 eM eN, ?_, ?_⟩
      · intro a'
        let a := eM.equiv.symm a'
        obtain ⟨b, hab⟩ := h.2.1 a
        refine ⟨eN.equiv b, ?_⟩
        have hr := ih hab
        convert hr using 1 <;> ext i <;> cases i <;>
          simp [Position.map, Position.extend, a]
      · intro b'
        let b := eN.equiv.symm b'
        obtain ⟨a, hab⟩ := h.2.2 b
        refine ⟨eM.equiv a, ?_⟩
        have hr := ih hab
        convert hr using 1 <;> ext i <;> cases i <;>
          simp [Position.map, Position.extend, b]

def Position.sum (P : Position ι α β) (Q : Position κ γ δ) :
    Position (Sum ι κ) (Sum α γ) (Sum β δ) where
  left
    | .inl i => .inl (P.left i)
    | .inr k => .inr (Q.left k)
  right
    | .inl i => .inl (P.right i)
    | .inr k => .inr (Q.right k)

theorem PartialIso.sum {M : Model Label α} {N : Model Label β}
    {R : Model Label γ} {S : Model Label δ}
    {P : Position ι α β} {Q : Position κ γ δ}
    (hP : PartialIso M N P) (hQ : PartialIso R S Q) :
    PartialIso (M.sum R) (N.sum S) (P.sum Q) := by
  constructor
  · intro i
    cases i with
    | inl i => exact hP.label i
    | inr k => exact hQ.label k
  · intro i j
    cases i <;> cases j <;> simp [Model.sum, Position.sum, hP.order, hQ.order]

def leftExtensionEquiv : Option (Sum ι κ) ≃ Sum (Option ι) κ where
  toFun
    | none => .inl none
    | some (.inl i) => .inl (some i)
    | some (.inr k) => .inr k
  invFun
    | .inl none => none
    | .inl (some i) => some (.inl i)
    | .inr k => some (.inr k)
  left_inv x := by cases x with | none => rfl | some x => cases x <;> rfl
  right_inv x := by cases x with | inl x => cases x <;> rfl | inr x => rfl

def rightExtensionEquiv : Option (Sum ι κ) ≃ Sum ι (Option κ) where
  toFun
    | none => .inr none
    | some (.inl i) => .inl i
    | some (.inr k) => .inr (some k)
  invFun
    | .inl i => some (.inl i)
    | .inr none => none
    | .inr (some k) => some (.inr k)
  left_inv x := by cases x with | none => rfl | some x => cases x <;> rfl
  right_inv x := by cases x with | inl x => rfl | inr x => cases x <;> rfl

/-- EF equivalence is preserved by ordered sum. -/
theorem EF.sum {M : Model Label α} {N : Model Label β}
    {R : Model Label γ} {S : Model Label δ}
    {q : ℕ} {P : Position ι α β} {Q : Position κ γ δ}
    (hP : EF M N q P) (hQ : EF R S q Q) :
    EF (M.sum R) (N.sum S) q (P.sum Q) := by
  induction q generalizing ι κ with
  | zero => exact PartialIso.sum hP hQ
  | succ q ih =>
      refine ⟨PartialIso.sum hP.1 hQ.1, ?_, ?_⟩
      · intro x
        cases x with
        | inl a =>
            obtain ⟨b, hab⟩ := hP.2.1 a
            have hsum := ih hab (hQ.weaken (by omega))
            refine ⟨.inl b, ?_⟩
            have hr := hsum.reindex
              (leftExtensionEquiv (ι := ι) (κ := κ))
            convert hr using 1 <;> ext i <;> cases i with
            | none => rfl
            | some i => cases i <;> rfl
        | inr c =>
            obtain ⟨d, hcd⟩ := hQ.2.1 c
            have hsum := ih (hP.weaken (by omega)) hcd
            refine ⟨.inr d, ?_⟩
            have hr := hsum.reindex
              (rightExtensionEquiv (ι := ι) (κ := κ))
            convert hr using 1 <;> ext i <;> cases i with
            | none => rfl
            | some i => cases i <;> rfl
      · intro x
        cases x with
        | inl b =>
            obtain ⟨a, hab⟩ := hP.2.2 b
            have hsum := ih hab (hQ.weaken (by omega))
            refine ⟨.inl a, ?_⟩
            have hr := hsum.reindex
              (leftExtensionEquiv (ι := ι) (κ := κ))
            convert hr using 1 <;> ext i <;> cases i with
            | none => rfl
            | some i => cases i <;> rfl
        | inr d =>
            obtain ⟨c, hcd⟩ := hQ.2.2 d
            have hsum := ih (hP.weaken (by omega)) hcd
            refine ⟨.inr c, ?_⟩
            have hr := hsum.reindex
              (rightExtensionEquiv (ι := ι) (κ := κ))
            convert hr using 1 <;> ext i <;> cases i with
            | none => rfl
            | some i => cases i <;> rfl

def Position.diagonal (p : ι → α) : Position ι α α where
  left := p
  right := p

theorem EF.refl (M : Model Label α) (q : ℕ) (p : ι → α) :
    EF M M q (Position.diagonal p) := by
  induction q generalizing ι with
  | zero => exact ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩
  | succ q ih =>
      refine ⟨⟨fun _ => rfl, fun _ _ => Iff.rfl⟩, ?_, ?_⟩
      · intro a
        refine ⟨a, ?_⟩
        have h := ih (fun i : Option ι => Option.elim i a p)
        convert h using 1 <;> ext i <;> cases i <;> rfl
      · intro a
        refine ⟨a, ?_⟩
        have h := ih (fun i : Option ι => Option.elim i a p)
        convert h using 1 <;> ext i <;> cases i <;> rfl

/-- Atomic information carried by a finite tuple. -/
def Atomic (Label : Type u) (ι : Type w) :=
  (ι → Label) × (ι → ι → Bool)

def Signature (Label : Type u) : ℕ → Type w → Type (max u w)
  | 0, ι => Atomic Label ι
  | q + 1, ι => Atomic Label ι × Finset (Signature Label q (Option ι))

noncomputable def signatureFintype [Fintype Label] :
    ∀ (q : ℕ) (ι : Type w) [Fintype ι], Fintype (Signature Label q ι)
  | 0, ι, _ => by
      classical
      unfold Signature Atomic
      infer_instance
  | q + 1, ι, _ => by
      classical
      letI : Fintype (Signature Label q (Option ι)) :=
        signatureFintype q (Option ι)
      unfold Signature Atomic
      infer_instance

noncomputable instance [Fintype Label] [Fintype ι] (q : ℕ) :
    Fintype (Signature Label q ι) := signatureFintype q ι

noncomputable instance [Fintype Label] [DecidableEq Label] [Fintype ι]
    [DecidableEq ι] (q : ℕ) : DecidableEq (Signature Label q ι) :=
  Classical.decEq _

noncomputable def atomic [Fintype ι] [DecidableEq ι]
    (M : Model Label α) (p : ι → α) : Atomic Label ι :=
  (fun i => M.label (p i), fun i j => decide (M.before (p i) (p j)))

noncomputable def signature [Fintype Label] [DecidableEq Label] :
    ∀ (q : ℕ) {ι : Type w} [Fintype ι] [DecidableEq ι],
      Model Label α → (ι → α) → Signature Label q ι
  | 0, _, _, _, M, p => atomic M p
  | q + 1, _, _, _, M, p =>
      (atomic M p,
        Finset.univ.filter fun S =>
          ∃ a : α, signature q M
            (fun i : Option _ => Option.elim i a p) = S)

@[simp] theorem signature_zero [Fintype Label] [DecidableEq Label]
    [Fintype ι] [DecidableEq ι] (M : Model Label α) (p : ι → α) :
    signature 0 M p = atomic M p := by
  change atomic M p = atomic M p
  rfl

@[simp] theorem signature_succ [Fintype Label] [DecidableEq Label]
    [Fintype ι] [DecidableEq ι] (q : ℕ)
    (M : Model Label α) (p : ι → α) :
    signature (q + 1) M p =
      (atomic M p,
        Finset.univ.filter fun S =>
          ∃ a : α, signature q M
            (fun i : Option ι => Option.elim i a p) = S) := by
  change
    (atomic M p,
      Finset.univ.filter fun S =>
        ∃ a : α, signature q M
          (fun i : Option ι => Option.elim i a p) = S) = _
  rfl

theorem atomic_eq_partialIso [Fintype ι] [DecidableEq ι]
    {M : Model Label α} {N : Model Label β} {P : Position ι α β}
    (h : atomic M P.left = atomic N P.right) : PartialIso M N P := by
  constructor
  · intro i
    exact congrFun (congrArg Prod.fst h) i
  · intro i j
    have hb := congrFun (congrFun (congrArg Prod.snd h) i) j
    simpa [atomic] using hb

theorem signature_eq_ef [Fintype Label] [DecidableEq Label]
    [Fintype ι] [DecidableEq ι]
    (q : ℕ) {M : Model Label α} {N : Model Label β}
    {P : Position ι α β}
    (h : signature q M P.left = signature q N P.right) : EF M N q P := by
  induction q generalizing ι with
  | zero =>
      change atomic M P.left = atomic N P.right at h
      apply atomic_eq_partialIso
      exact h
  | succ q ih =>
      change
        (atomic M P.left,
          Finset.univ.filter fun S =>
            ∃ a : α, signature q M
              (fun i : Option ι => Option.elim i a P.left) = S) =
        (atomic N P.right,
          Finset.univ.filter fun S =>
            ∃ b : β, signature q N
              (fun i : Option ι => Option.elim i b P.right) = S) at h
      have hatomic : atomic M P.left = atomic N P.right :=
        congrArg Prod.fst h
      have hsets := congrArg Prod.snd h
      change
        (Finset.univ.filter fun S =>
          ∃ a : α, signature q M
            (fun i : Option ι => Option.elim i a P.left) = S) =
        (Finset.univ.filter fun S =>
          ∃ b : β, signature q N
            (fun i : Option ι => Option.elim i b P.right) = S) at hsets
      refine ⟨atomic_eq_partialIso hatomic, ?_, ?_⟩
      · intro a
        let S := signature q M
          (fun i : Option ι => Option.elim i a P.left)
        have hleft : S ∈
            Finset.univ.filter (fun S =>
              ∃ a : α, signature q M
                (fun i : Option ι => Option.elim i a P.left) = S) := by
          classical
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, rfl⟩
        have hright : S ∈
            Finset.univ.filter (fun S =>
              ∃ b : β, signature q N
                (fun i : Option ι => Option.elim i b P.right) = S) := by
          rw [← hsets]
          exact hleft
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hright
        obtain ⟨b, hb⟩ := hright
        refine ⟨b, ih ?_⟩
        dsimp [S] at hb ⊢
        have hleftFun : (P.extend a b).left =
            (fun i : Option ι => Option.elim i a P.left) := by
          funext i
          cases i <;> rfl
        have hrightFun : (P.extend a b).right =
            (fun i : Option ι => Option.elim i b P.right) := by
          funext i
          cases i <;> rfl
        rw [hleftFun, hrightFun]
        exact hb.symm
      · intro b
        let S := signature q N
          (fun i : Option ι => Option.elim i b P.right)
        have hright : S ∈
            Finset.univ.filter (fun S =>
              ∃ b : β, signature q N
                (fun i : Option ι => Option.elim i b P.right) = S) := by
          classical
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨b, rfl⟩
        have hleft : S ∈
            Finset.univ.filter (fun S =>
              ∃ a : α, signature q M
                (fun i : Option ι => Option.elim i a P.left) = S) := by
          rw [hsets]
          exact hright
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hleft
        obtain ⟨a, ha⟩ := hleft
        refine ⟨a, ih ?_⟩
        dsimp [S] at ha ⊢
        have hleftFun : (P.extend a b).left =
            (fun i : Option ι => Option.elim i a P.left) := by
          funext i
          cases i <;> rfl
        have hrightFun : (P.extend a b).right =
            (fun i : Option ι => Option.elim i b P.right) := by
          funext i
          cases i <;> rfl
        rw [hleftFun, hrightFun]
        exact ha

def emptyPosition (α β : Type*) : Position Empty α β where
  left := Empty.elim
  right := Empty.elim

/-- Among one more structures than there are rank-`q` signatures, two have
the same empty-tuple signature. -/
theorem finite_signature_pigeonhole [Fintype Label] [DecidableEq Label]
    (q : ℕ) (family : ℕ → Σ α : Type v, Model Label α) :
    ∃ n m : ℕ, n < m ∧
      signature q (family n).2 (Empty.elim) =
        signature q (family m).2 (Empty.elim) := by
  classical
  let S := Signature Label q Empty
  let card := Fintype.card S
  let f : Fin (card + 1) → S := fun i =>
    signature q (family i.val).2 Empty.elim
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    have : card + 1 ≤ card := by simpa [card, S] using hcard
    omega
  rw [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, heq, hij⟩ := hnot
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ⟨i.val, j.val, hij, heq⟩
  · exact ⟨j.val, i.val, hji, heq.symm⟩

end Temporal.OrderEF
