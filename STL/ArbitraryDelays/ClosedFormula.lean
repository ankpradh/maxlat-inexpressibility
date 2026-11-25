module

public import STL.ArbitraryDelays.ClosedMarker
public import STL.ArbitraryDelays.Agreement

/-! The encoding for the `closed` until convention. The marker lies `a` time
units before the first empty time, and paired observations at `v` and
`v + a` cover the whole coded busy interval. -/

@[expose] public section

namespace STL.ClosedDelayEncoding

noncomputable section

open Common.Queue ArbitraryDelayEncoding DelayCoding

def shiftedBitSet (C : Coding Pattern) (a : ℝ) (e : Event) : Set ℝ :=
  {x | sat .halfOpen (signal (C.decode x).1) (parity e) ((C.decode x).2 - x + a)}

def eventMatch (C : Coding Pattern) (a : ℝ) (e : Event) : Formula :=
  .and (equivalence (parity e) (marker a (bitSet C e) .top))
    (equivalence (punctual a (parity e)) (marker a (shiftedBitSet C a e) .top))

def matchesParity (C : Coding Pattern) (a : ℝ) : Formula :=
  .and (eventMatch C a .arrival) (eventMatch C a .departure)

def endMatch (C : Coding Pattern) (a : ℝ) (e : Event) : Formula :=
  equivalence (marker a Set.univ (punctual a (parity e))) (marker a (endBitSet C e) .top)

def goodCode (C : Coding Pattern) (a Δ : ℝ) : Formula :=
  .and busy (.and (.neg (emptyWithin (2 * a)))
    (.and (marker a (tagSet C Δ) .top)
    (.and (sampled a (matchesParity C a))
    (.and (endMatch C a .arrival) (endMatch C a .departure)))))

def latencyFormula (C : Coding Pattern) (a Δ : ℝ) : Formula :=
  always (implication busy (rightClosure
    (UntilTranslation.disjunction (emptyWithin Δ) (goodCode C a Δ))))

theorem marker_test_iff {s : Signal} {c T a : ℝ} (h : FirstEmpty s c T)
    (ha : 0 < a) (hcH : c ≤ T - a) (J : Set ℝ) :
    sat .closed s (marker a J .top) c ↔ T - c ∈ J := by
  simpa only [sat, and_true] using marker_iff h ha hcH J .top

theorem eventMatch_iff {w : Word} {c T a : ℝ} (h : FirstEmpty (signal w) c T)
    (ha : 0 < a) (hcH : c ≤ T - a) (C : Coding Pattern) (e : Event) :
    sat .closed (signal w) (eventMatch C a e) c ↔
      (count w e c % 2 = 0 ↔ count (C.decode (T - c)).1 e ((C.decode (T - c)).2 - (T - c)) % 2 = 0) ∧
      (count w e (c + a) % 2 = 0 ↔ count (C.decode (T - c)).1 e ((C.decode (T - c)).2 - (T - c) + a) % 2 = 0) := by
  change (sat .closed (signal w) (equivalence _ _) c ∧ sat .closed (signal w) (equivalence _ _) c) ↔ _
  rw [sat_equivalence, sat_equivalence, marker_test_iff h ha hcH, marker_test_iff h ha hcH,
    sat_punctual a ha.le _ _ h.start_nonneg]
  simp only [sat_parity, ArbitraryDelayEncoding.sat_parity_word, bitSet, shiftedBitSet, Set.mem_ofPred_eq]

theorem match_observation {w : Word} {c T a : ℝ} (h : FirstEmpty (signal w) c T)
    (ha : 0 < a) (hcH : c ≤ T - a) (C : Coding Pattern)
    (hm : sat .closed (signal w) (matchesParity C a) c) (e : Event) :
      (count w e c % 2 = 0 ↔ count (C.decode (T - c)).1 e ((C.decode (T - c)).2 - (T - c)) % 2 = 0) ∧
      (count w e (c + a) % 2 = 0 ↔ count (C.decode (T - c)).1 e ((C.decode (T - c)).2 - (T - c) + a) % 2 = 0) := by
  cases e with
  | arrival => exact (eventMatch_iff h ha hcH C _).mp hm.1
  | departure => exact (eventMatch_iff h ha hcH C _).mp hm.2

theorem endMatch_iff {w : Word} {c T a : ℝ} (h : FirstEmpty (signal w) c T)
    (ha : 0 < a) (hcH : c ≤ T - a) (C : Coding Pattern) (e : Event) :
    sat .closed (signal w) (endMatch C a e) c ↔
      (count w e T % 2 = 0 ↔ count (C.decode (T - c)).1 e (C.decode (T - c)).2 % 2 = 0) := by
  rw [endMatch, sat_equivalence, marker_iff h ha hcH,
    marker_test_iff h ha hcH]
  have htime : T - a + a = T := by ring
  simp only [Set.mem_univ, true_and,
    sat_punctual a ha.le _ _ (h.start_nonneg.trans hcH), htime,
    sat_parity, ArbitraryDelayEncoding.sat_parity_word, endBitSet, Set.mem_ofPred_eq]

theorem goodCode_implies_codeAt (C : Coding Pattern) (a : ℚ) (ha : 0 < (a : ℝ))
    (Δ : ℝ) {w : Word} (hw : Valid w) {c : ℝ} (hc : 0 ≤ c)
    (hs : sat .closed (signal w) (goodCode C a Δ) c) :
    ∃ T, ArbitraryDelayEncoding.CodeAt C Δ w c T := by
  rcases hs with ⟨hbusy, hno, htag, hnoMis, hEA, hED⟩
  have hfuture : ∃ u, c ≤ u ∧ sat .halfOpen (signal w) empty u := by
    rcases htag with ⟨H, hH, hcH, _, ⟨hlead, _⟩, _⟩
    obtain ⟨v, hHv, _, hv⟩ := (sat_rightClosure _ _ hH).mp hlead.1 1 (by norm_num)
    obtain ⟨u, _, hvu, _, he⟩ := (sat_eventually _ _ _ _).mp hv
    exact ⟨u, hcH.trans (hHv.trans hvu), he⟩
  obtain ⟨T, hF⟩ := firstEmpty_of_future hw hc hbusy hfuture
  have hgap : 2 * (a : ℝ) < T - c := by
    by_contra hn
    apply hno
    apply (sat_eventually _ _ _ _).mpr
    exact ⟨T, hc.trans hF.start_lt.le, hF.start_lt.le,
      ⟨by linarith [hF.start_lt], le_of_not_gt hn⟩, hF.empty_at⟩
  have hcH : c ≤ T - a := by linarith
  refine ⟨T, hF, (marker_test_iff hF ha hcH _).mp htag, ?_, ?_⟩
  · intro v hcv hvT hq e
    by_cases hvH : v ≤ T - a
    · have hm := (sampled_iff hF ha hcH _).mp hnoMis v hcv hvH hq
      have hV := hF.at_later hcv hvT
      have hb := (match_observation hV ha hvH C hm e).1
      rw [decoder_at_sample C hq] at hb
      have ht : (C.decode (T - c)).2 - (T - v) = v + ((C.decode (T - c)).2 - T) := by ring
      simpa only [ht] using hb
    · let y := v - (a : ℝ)
      have hcy : c ≤ y := by dsimp [y]; linarith
      have hyH : y ≤ T - a := by dsimp [y]; linarith
      have hyT : y < T := by dsimp [y]; linarith
      have hyq : y - c ∈ rationalDelays := by
        obtain ⟨q, hq⟩ := hq
        refine ⟨q - a, ?_⟩
        push_cast
        dsimp [y]
        linarith
      have hm := (sampled_iff hF ha hcH _).mp hnoMis y hcy hyH hyq
      have hY := hF.at_later hcy hyT
      have hb := (match_observation hY ha hyH C hm e).2
      rw [decoder_at_sample C hyq] at hb
      have ht : (C.decode (T - c)).2 - (T - y) + a = v + ((C.decode (T - c)).2 - T) := by dsimp [y]; ring
      have hy : y + a = v := by dsimp [y]; ring
      simpa only [ht, hy] using hb
  · intro e
    cases e with
    | arrival => exact (endMatch_iff hF ha hcH C _).mp hEA
    | departure => exact (endMatch_iff hF ha hcH C _).mp hED

theorem codeAt_implies_goodCode (C : Coding Pattern) (a : ℝ) (ha : 0 < a) (Δ : ℝ)
    {w : Word} {c T : ℝ} (h : ArbitraryDelayEncoding.CodeAt C Δ w c T) (hgap : 2 * a < T - c) :
    sat .closed (signal w) (goodCode C a Δ) c := by
  have hcH : c ≤ T - a := by linarith
  refine ⟨h.first.busy_before c le_rfl h.first.start_lt, ?_,
    (marker_test_iff h.first ha hcH _).mpr h.tag, ?_, ?_, ?_⟩
  · intro he
    obtain ⟨u, _, hcu, huI, he⟩ := (sat_eventually _ _ _ _).mp he
    have huT : u < T := by linarith [huI.2]
    exact busy_not_empty _ _ (h.first.busy_before u hcu huT) he
  · apply (sampled_iff h.first ha hcH _).mpr
    intro v hcv hvH hq
    have hvT : v < T := by linarith
    have hV := h.first.at_later hcv hvT
    have hbits (e : Event) : sat .closed (signal w) (eventMatch C a e) v := by
      apply (eventMatch_iff hV ha hvH C e).mpr
      rw [decoder_at_sample C hq]
      have hp := h.parities v hcv hvT.le e
      have hp' := h.parities (v + a) (by linarith) (by linarith) e
      have ht : (C.decode (T - c)).2 - (T - v) = v + ((C.decode (T - c)).2 - T) := by ring
      have ht' : v + ((C.decode (T - c)).2 - T) + a = v + a + ((C.decode (T - c)).2 - T) := by ring
      rw [ht, ht', hp, hp']
      exact ⟨Iff.rfl, Iff.rfl⟩
    exact ⟨hbits .arrival, hbits .departure⟩
  · exact (endMatch_iff h.first ha hcH C .arrival).mpr (h.ends .arrival)
  · exact (endMatch_iff h.first ha hcH C .departure).mpr (h.ends .departure)

end

end STL.ClosedDelayEncoding
