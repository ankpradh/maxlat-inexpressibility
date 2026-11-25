module

public import STL.StrictWords

/-! Finite-word cuts, translations, and reconstruction from parity. -/

@[expose] public section

namespace STL.WordCuts

noncomputable section

open Common.Queue

def through (w : Word) (T : ℝ) : Word := w.filter fun q => decide (q.1 ≤ T)
def suffix (w : Word) (c : ℝ) : Word := w.filter fun q => decide (c < q.1)
def between (w : Word) (c T : ℝ) : Word := through (suffix w c) T
def shift (w : Word) (δ : ℝ) : Word := w.map fun q => (q.1 + δ, q.2)

theorem count_through (w : Word) (e : Event) (T t : ℝ) :
    count (through w T) e t = count w e (min t T) := by
  simp only [count, through, List.filter_filter]
  congr 2
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [and_left_comm, and_comm]

theorem count_shift (w : Word) (e : Event) (δ t : ℝ) :
    count (shift w δ) e t = count w e (t - δ) := by
  simp [count, shift, List.filter_map, Function.comp_def, le_sub_iff_add_le]

theorem count_suffix_partition (w : Word) (e : Event) {c t : ℝ} (hct : c ≤ t) :
    count w e t = count w e c + count (suffix w c) e t := by
  induction w with
  | nil => simp [suffix, count]
  | cons q w ih =>
      by_cases hc : c < q.1
      · have hnc : ¬ q.1 ≤ c := not_le_of_gt hc
        simp only [suffix, List.filter_cons, decide_eq_true_eq, hc, ite_true,
          count_cons] at ih ⊢
        simp only [hnc, and_false, ite_false, zero_add]
        omega
      · have hqc : q.1 ≤ c := le_of_not_gt hc
        have hqt : q.1 ≤ t := hqc.trans hct
        simp only [suffix, List.filter_cons, decide_eq_true_eq, hc, ite_false,
          count_cons] at ih ⊢
        simp only [hqc, hqt, and_true]
        omega

theorem count_between (w : Word) (e : Event) {c T t : ℝ}
    (hct : c ≤ t) (hcT : c ≤ T) :
    count (between w c T) e t = count w e (min t T) - count w e c := by
  rw [between, count_through]
  have hp := count_suffix_partition w e (le_min hct hcT)
  omega

theorem count_between_le_suffix (w : Word) (e : Event) (c T t : ℝ) :
    count (between w c T) e t ≤ count (suffix w c) e t := by
  rw [between, count_through]
  exact (count_isClock (suffix w c) e).1 (min_le_left _ _)

theorem mem_between {w : Word} {q : ℝ × Event} {c T : ℝ} :
    q ∈ between w c T ↔ q ∈ w ∧ c < q.1 ∧ q.1 ≤ T := by
  simp [between, through, suffix, and_comm]

theorem between_strictTimed {w : Word} {c T : ℝ}
    (hw : w.Pairwise (fun q q' => q.1 < q'.1)) (hc : 0 ≤ c) :
    StrictTimed (between w c T) := by
  constructor
  · intro q hq
    exact (hc.trans (mem_between.mp hq).2.1.le)
  · unfold between through suffix
    exact (hw.filter _).filter _

theorem shift_pairwise {w : Word} (hw : w.Pairwise (fun q q' => q.1 < q'.1))
    (δ : ℝ) : (shift w δ).Pairwise (fun q q' => q.1 < q'.1) := by
  simpa only [shift, List.pairwise_map, add_lt_add_iff_right] using hw

theorem count_between_before {w : Word} {c T t : ℝ} (ht : t < c) (e : Event) :
    count (between w c T) e t = 0 := by
  apply count_zero_before _ e
  intro q hq
  exact ht.trans (mem_between.mp hq).2.1

theorem between_eq_suffix {w : Word} {c T : ℝ} (hT : ∀ q ∈ w, q.1 ≤ T) :
    between w c T = suffix w c := by
  unfold between through
  apply List.filter_eq_self.mpr
  intro q hq
  have hq' : q ∈ w := (List.mem_filter.mp hq).1
  simpa using hT q hq'

theorem between_eq_of_parities {w w' : Word} {c T : ℝ}
    (hw : w.Pairwise (fun q q' => q.1 < q'.1))
    (hw' : w'.Pairwise (fun q q' => q.1 < q'.1)) (hc : 0 ≤ c) (hcT : c ≤ T)
    (hp : ∀ u, c ≤ u → u ≤ T → ∀ e, count w e u % 2 = count w' e u % 2) :
    between w c T = between w' c T := by
  apply eq_of_paritiesAgree (between_strictTimed hw hc) (between_strictTimed hw' hc)
  intro t _ e
  by_cases htc : t < c
  · rw [count_between_before htc, count_between_before htc]
  · have hct : c ≤ t := le_of_not_gt htc
    rw [count_between w e hct hcT, count_between w' e hct hcT]
    have hp1 := hp (min t T) (le_min hct hcT) (min_le_right _ _) e
    have hp0 := hp c le_rfl hcT e
    have hm1 := (count_isClock w e).1 (le_min hct hcT)
    have hm2 := (count_isClock w' e).1 (le_min hct hcT)
    omega

/-- Future parity agreement and a common empty endpoint transfer a current
latency bound. The words may differ by arbitrary equal offsets in their past
arrival and departure counts; only the future strict event sequences matter. -/
theorem latency_bound_of_parity_match {w w' : Word} {c T Δ : ℝ}
    (hw : w.Pairwise (fun q q' => q.1 < q'.1))
    (hw' : w'.Pairwise (fun q q' => q.1 < q'.1)) (hc : 0 ≤ c) (hcT : c ≤ T)
    (hΔ : 0 ≤ Δ)
    (hp : ∀ u, c ≤ u → u ≤ T → ∀ e, count w e u % 2 = count w' e u % 2)
    (he : count w .arrival T = count w .departure T)
    (he' : count w' .arrival T = count w' .departure T)
    (hend : ∀ q ∈ w', q.1 ≤ T)
    (hb : count w' .arrival c ≤ count w' .departure (c + Δ)) :
    count w .arrival c ≤ count w .departure (c + Δ) := by
  have hf := between_eq_of_parities hw hw' hc hcT hp
  have hA := congrArg (fun v => count v .arrival T) hf
  have hD := congrArg (fun v => count v .departure T) hf
  have hDΔ := congrArg (fun v => count v .departure (c + Δ)) hf
  have hpartA := count_suffix_partition w .arrival hcT
  have hpartD := count_suffix_partition w .departure hcT
  have hpartA' := count_suffix_partition w' .arrival hcT
  have hpartD' := count_suffix_partition w' .departure hcT
  have hpartΔ := count_suffix_partition w .departure (show c ≤ c + Δ by linarith)
  have hpartΔ' := count_suffix_partition w' .departure (show c ≤ c + Δ by linarith)
  have hle := count_between_le_suffix w .departure c T (c + Δ)
  rw [between_eq_suffix hend] at hDΔ
  rw [count_between w .arrival hcT hcT, count_between w' .arrival hcT hcT,
    min_self] at hA
  rw [count_between w .departure hcT hcT, count_between w' .departure hcT hcT,
    min_self] at hD
  have hma := (count_isClock w .arrival).1 hcT
  have hmd := (count_isClock w .departure).1 hcT
  have hma' := (count_isClock w' .arrival).1 hcT
  have hmd' := (count_isClock w' .departure).1 hcT
  omega

end

end STL.WordCuts
