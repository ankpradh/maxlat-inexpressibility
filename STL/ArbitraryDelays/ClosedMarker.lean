module

public import STL.ArbitraryDelays.ClosedTopology

/-! The `lead` marker is true exactly `a` time units before the next empty
time. Its `guard` remains true at the marker, so until under the `closed`
convention can select it exactly, without translating from another until
convention. -/

@[expose] public section

namespace STL.ClosedDelayEncoding

noncomputable section

open ArbitraryDelayEncoding

def nearEmpty (a : ℝ) : Formula := eventually (Set.Ioo 0 a) empty
def guard (a : ℝ) : Formula := .neg (nearEmpty a)
def lead (a : ℝ) : Formula := .and (rightClosure (nearEmpty a)) (guard a)
def marker (a : ℝ) (J : Set ℝ) (R : Formula) : Formula :=
  .until {d | d + a ∈ J} (guard a) (.and (lead a) R)
def sampled (a : ℝ) (φ : Formula) : Formula :=
  .neg (.until rationalDelays (guard a) (.and (guard a) (.neg φ)))
def emptyWithin (b : ℝ) : Formula := eventually (Set.Icc 0 b) empty

theorem nearEmpty_iff {s : Signal} {c T v a : ℝ} (h : FirstEmpty s c T)
    (hcv : c ≤ v) (hvT : v < T) :
    sat .closed s (nearEmpty a) v ↔ T - v < a := by
  rw [nearEmpty, sat_eventually]
  constructor
  · rintro ⟨u, _, hvu, huI, he⟩
    have hTu : T ≤ u := by
      by_contra hn
      exact busy_not_empty s u (h.busy_before u (hcv.trans hvu) (lt_of_not_ge hn)) he
    have hu := huI.2
    linarith
  · intro hlt
    exact ⟨T, h.start_nonneg.trans h.start_lt.le, hvT.le, ⟨by linarith, hlt⟩, h.empty_at⟩

theorem guard_before {s : Signal} {c T v a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcv : c ≤ v) (hvH : v ≤ T - a) : sat .closed s (guard a) v := by
  intro hn
  have := (nearEmpty_iff h hcv (by linarith : v < T)).mp hn
  linarith

theorem near_after {s : Signal} {c T v a : ℝ} (h : FirstEmpty s c T)
    (hcv : c ≤ v) (hHv : T - a < v) (hvT : v < T) : sat .closed s (nearEmpty a) v :=
  (nearEmpty_iff h hcv hvT).mpr (by linarith)

theorem lead_at {s : Signal} {c T a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcH : c ≤ T - a) : sat .closed s (lead a) (T - a) := by
  refine ⟨(sat_rightClosure _ _ (h.start_nonneg.trans hcH)).mpr ?_, guard_before h ha hcH le_rfl⟩
  intro ε hε
  let δ := min (ε / 2) (a / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδa : δ ≤ a / 2 := min_le_right _ _
  refine ⟨T - a + δ, by linarith, by linarith, ?_⟩
  exact near_after h (by linarith) (by linarith) (by linarith)

theorem not_lead_before {s : Signal} {c T v a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcv : c ≤ v) (hvH : v < T - a) : ¬ sat .closed s (lead a) v := by
  intro hl
  obtain ⟨u, hvu, huH, hnear⟩ := (sat_rightClosure _ _ (h.start_nonneg.trans hcv)).mp hl.1
    ((T - a - v) / 2) (by linarith)
  exact guard_before h ha (hcv.trans hvu) (by linarith) hnear

theorem guard_witness_le {s : Signal} {c T u a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcH : c ≤ T - a)
    (hleft : ∀ v, 0 ≤ v → c ≤ v ∧ v ≤ u → sat .closed s (guard a) v) : u ≤ T - a := by
  by_contra hn
  have hHu : T - a < u := lt_of_not_ge hn
  let δ := min (u - (T - a)) a / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith) ha) (by norm_num)
  have hδu : δ ≤ (u - (T - a)) / 2 := by dsimp [δ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδa : δ ≤ a / 2 := by dsimp [δ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hcv : c ≤ T - a + δ := by linarith
  have hg := hleft (T - a + δ) (h.start_nonneg.trans hcv) ⟨hcv, by linarith⟩
  exact hg (near_after h hcv (by linarith) (by linarith))

theorem marker_iff {s : Signal} {c T a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcH : c ≤ T - a) (J : Set ℝ) (R : Formula) :
    sat .closed s (marker a J R) c ↔ T - c ∈ J ∧ sat .closed s R (T - a) := by
  constructor
  · rintro ⟨u, _, hcu, hJ, ⟨hlead, hR⟩, hleft⟩
    have huH := guard_witness_le h ha hcH hleft
    have hu : u = T - a := by
      rcases huH.eq_or_lt with he | hlt
      · exact he
      · exact False.elim (not_lead_before h ha hcu hlt hlead)
    subst u
    have hd : T - a - c + a = T - c := by ring
    exact ⟨hd ▸ hJ, hR⟩
  · rintro ⟨hJ, hR⟩
    refine ⟨T - a, h.start_nonneg.trans hcH, hcH, ?_, ⟨lead_at h ha hcH, hR⟩, ?_⟩
    · change T - a - c + a ∈ J
      convert hJ using 1
      ring
    · intro v _ hv
      exact guard_before h ha hv.1 hv.2

theorem sampled_iff {s : Signal} {c T a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcH : c ≤ T - a) (φ : Formula) :
    sat .closed s (sampled a φ) c ↔
      ∀ v, c ≤ v → v ≤ T - a → v - c ∈ rationalDelays → sat .closed s φ v := by
  constructor
  · intro hn v hcv hvH hq
    by_contra hφ
    exact hn ⟨v, h.start_nonneg.trans hcv, hcv, hq,
      ⟨guard_before h ha hcv hvH, hφ⟩,
      fun u _ hu => guard_before h ha hu.1 (hu.2.trans hvH)⟩
  · intro hφ
    rintro ⟨v, _, hcv, hq, ⟨_, hn⟩, hleft⟩
    have hvH := guard_witness_le h ha hcH hleft
    exact hn (hφ v hcv hvH hq)

theorem emptyWithin_bound {w : Word} (_hw : Valid w) {c Δ : ℝ} (_hc : 0 ≤ c)
    (h : sat .closed (signal w) (emptyWithin Δ) c) :
    count w .arrival c ≤ count w .departure (c + Δ) := by
  obtain ⟨u, hu, hcu, huI, he⟩ := (sat_eventually _ _ _ _).mp h
  have ha := (count_isClock w .arrival).1 hcu
  have hd := (count_isClock w .departure).1 (show u ≤ c + Δ by linarith [huI.2])
  have hempty := (sat_empty_word _ _).mp he
  omega

end

end STL.ClosedDelayEncoding
