module

public import STL.ArbitraryDelays.QueueEnd
public import STL.UntilTranslation

/-! Future closure and first-empty markers for the `closed` until convention. -/

@[expose] public section

namespace STL.ClosedDelayEncoding

noncomputable section

open ArbitraryDelayEncoding

def eventually (I : Set ℝ) (φ : Formula) : Formula := .until I .top φ
def punctual (a : ℝ) (φ : Formula) : Formula := eventually {a} φ

theorem sat_eventually (I : Set ℝ) (φ : Formula) (s : Signal) (t : ℝ) :
    sat .closed s (eventually I φ) t ↔
      ∃ u, 0 ≤ u ∧ t ≤ u ∧ u - t ∈ I ∧ sat .closed s φ u := by
  simp only [eventually, sat, witnessOrder]
  constructor
  · rintro ⟨u, h0, htu, hI, hφ, _⟩; exact ⟨u, h0, htu, hI, hφ⟩
  · rintro ⟨u, h0, htu, hI, hφ⟩; exact ⟨u, h0, htu, hI, hφ, fun _ _ _ => trivial⟩

theorem sat_punctual (a : ℝ) (ha : 0 ≤ a) (φ : Formula) (s : Signal)
    {t : ℝ} (ht : 0 ≤ t) : sat .closed s (punctual a φ) t ↔ sat .closed s φ (t + a) := by
  rw [punctual, sat_eventually]
  constructor
  · rintro ⟨u, _, _, hu, hφ⟩
    have he : u = t + a := by change u - t = a at hu; linarith
    simpa only [he] using hφ
  · intro hφ
    exact ⟨t + a, by linarith, by linarith, by simp, hφ⟩

@[simp] theorem sat_empty (s : Signal) (t : ℝ) :
    sat .closed s empty t ↔ sat .halfOpen s empty t := Iff.rfl
@[simp] theorem sat_busy (s : Signal) (t : ℝ) :
    sat .closed s busy t ↔ sat .halfOpen s busy t := Iff.rfl
@[simp] theorem sat_parity (s : Signal) (e : Common.Queue.Event) (t : ℝ) :
    sat .closed s (parity e) t ↔ sat .halfOpen s (parity e) t := by cases e <;> rfl

theorem sat_implication (s : Signal) (φ ψ : Formula) (t : ℝ) :
    sat .closed s (implication φ ψ) t ↔ (sat .closed s φ t → sat .closed s ψ t) := by
  simp [implication, sat]

theorem sat_equivalence (s : Signal) (φ ψ : Formula) (t : ℝ) :
    sat .closed s (equivalence φ ψ) t ↔ (sat .closed s φ t ↔ sat .closed s ψ t) := by
  simp only [equivalence, sat, sat_implication]
  tauto

theorem sat_always (s : Signal) (φ : Formula) {t : ℝ} (ht : 0 ≤ t) :
    sat .closed s (always φ) t ↔ ∀ u, t ≤ u → sat .closed s φ u := by
  constructor
  · intro h u hu
    by_contra hn
    exact h ⟨u, ht.trans hu, hu, Set.mem_univ _, hn, fun _ _ _ => trivial⟩
  · intro h
    rintro ⟨u, _, hu, _, hn, _⟩
    exact hn (h u hu)

theorem sat_rightClosure (s : Signal) (φ : Formula) {t : ℝ} (ht : 0 ≤ t) :
    sat .closed s (rightClosure φ) t ↔
      ∀ ε : ℝ, 0 < ε → ∃ u, t ≤ u ∧ u < t + ε ∧ sat .closed s φ u := by
  constructor
  · intro h ε hε
    by_contra hn
    push Not at hn
    apply h
    refine ⟨t + ε / 2, by linarith, by dsimp [witnessOrder]; linarith,
      by simp only [Set.mem_Ioi]; linarith, trivial, ?_⟩
    intro v _ hv
    exact hn v hv.1 (by dsimp [intermediate] at hv; linarith)
  · intro h
    rintro ⟨u, _, _, hu, _, hleft⟩
    have htu : t < u := sub_pos.mp hu
    obtain ⟨v, hv, hvu, hφ⟩ := h (u - t) (sub_pos.mpr htu)
    exact hleft v (ht.trans hv) ⟨hv, by linarith⟩ hφ

end

end STL.ClosedDelayEncoding
