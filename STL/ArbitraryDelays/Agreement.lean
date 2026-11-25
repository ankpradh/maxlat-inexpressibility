module

public import STL.ArbitraryDelays.Formula
public import STL.WordCuts

/-! `CodeAt C Δ w c T` holds when `T` is the first empty time after `c` and
the parities of `w` agree with those of the word decoded from `T - c` at
rational delays and at `T`. Under the `halfOpen` until convention,
`goodCode` holds at a time `c ≥ 0` exactly when `CodeAt` holds for some
`T`. -/

@[expose] public section

namespace STL.ArbitraryDelayEncoding

noncomputable section

open Common.Queue DelayCoding

theorem FirstEmpty.sampled_iff {s : Signal} {c T : ℝ} (h : FirstEmpty s c T)
    (φ : Formula) :
    sat .halfOpen s (.neg (.until rationalDelays busy (.and busy (.neg φ)))) c ↔
      ∀ v, c ≤ v → v < T → v - c ∈ rationalDelays → sat .halfOpen s φ v := by
  constructor
  · intro hn v hcv hvT hq
    by_contra hφ
    exact hn ⟨v, h.start_nonneg.trans hcv, hcv, hq,
      ⟨h.busy_before v hcv hvT, hφ⟩,
      fun u _ hu => h.busy_before u hu.1 (hu.2.trans hvT)⟩
  · intro hφ
    rintro ⟨v, _, hcv, hq, ⟨hb, hn⟩, hleft⟩
    have hvT : v < T := by
      by_contra hnv
      rcases (le_of_not_gt hnv).eq_or_lt with hTv | hTv
      · exact busy_not_empty s v hb (hTv ▸ h.empty_at)
      · exact busy_not_empty s T
          (hleft T (h.start_nonneg.trans h.start_lt.le) ⟨h.start_lt.le, hTv⟩) h.empty_at
    exact hn (hφ v hcv hvT hq)

theorem FirstEmpty.matchesBits_iff {s : Signal} {c T : ℝ} (h : FirstEmpty s c T)
    (C : Coding Pattern) :
    sat .halfOpen s (matchesBits C) c ↔
      (sat .halfOpen s (parity .arrival) c ↔
        sat .halfOpen (signal (C.decode (T - c)).1) (parity .arrival)
          ((C.decode (T - c)).2 - (T - c))) ∧
      (sat .halfOpen s (parity .departure) c ↔
        sat .halfOpen (signal (C.decode (T - c)).1) (parity .departure)
          ((C.decode (T - c)).2 - (T - c))) := by
  simp only [matchesBits, sat, sat_equivalence, h.marker_iff, bitSet, Set.mem_ofPred_eq]

theorem FirstEmpty.matchesEndBit_iff {s : Signal} {c T : ℝ} (h : FirstEmpty s c T)
    (C : Coding Pattern) (e : Event) :
    sat .halfOpen s (matchesEndBit C e) c ↔
      (sat .halfOpen s (parity e) T ↔
        sat .halfOpen (signal (C.decode (T - c)).1) (parity e) (C.decode (T - c)).2) := by
  rw [matchesEndBit, sat_equivalence,
    h.until_iff Set.univ (.and empty (parity e)) (fun _ h => h.1), h.marker_iff]
  simp only [Set.mem_univ, true_and, sat, h.empty_at, endBitSet, Set.mem_ofPred_eq]

structure CodeAt (C : Coding Pattern) (Δ : ℝ) (w : Word) (c T : ℝ) : Prop where
  first : FirstEmpty (signal w) c T
  tag : T - c ∈ tagSet C Δ
  samples : ∀ v, c ≤ v → v < T → v - c ∈ rationalDelays → ∀ e,
    (count w e v % 2 = 0 ↔ count (C.decode (T - c)).1 e
      (v + ((C.decode (T - c)).2 - T)) % 2 = 0)
  ends : ∀ e, count w e T % 2 = 0 ↔
    count (C.decode (T - c)).1 e (C.decode (T - c)).2 % 2 = 0

theorem decoder_at_sample (C : Coding Pattern) {c T v : ℝ}
    (hq : v - c ∈ rationalDelays) : C.decode (T - v) = C.decode (T - c) := by
  obtain ⟨q, hq⟩ := hq
  apply C.eq_of_sub_rat (q := -q)
  push_cast
  linarith

theorem goodCode_implies_codeAt (C : Coding Pattern) (Δ : ℝ) (w : Word)
    {c : ℝ} (hc : 0 ≤ c) (hs : sat .halfOpen (signal w) (goodCode C Δ) c) :
    ∃ T, CodeAt C Δ w c T := by
  rcases hs with ⟨hb, ⟨hmarker, hno, hEA, hED⟩⟩
  obtain ⟨T, _, hcT, htag, hempty, hbefore⟩ := hmarker
  have hcT' : c < T := by
    rcases hcT.eq_or_lt with heq | hlt
    · exact False.elim (busy_not_empty (signal w) c hb (heq.symm ▸ hempty))
    · exact hlt
  have hF : FirstEmpty (signal w) c T :=
    ⟨hc, hcT', hempty, fun v hcv hvT => hbefore v (hc.trans hcv) ⟨hcv, hvT⟩⟩
  refine ⟨T, hF, htag, ?_, ?_⟩
  · intro v hcv hvT hq e
    have hm := (hF.sampled_iff (matchesBits C)).mp hno v hcv hvT hq
    have hV := hF.at_later hcv hvT
    have hbits := (hV.matchesBits_iff C).mp hm
    rw [decoder_at_sample C hq] at hbits
    have htime : (C.decode (T - c)).2 - (T - v) = v + ((C.decode (T - c)).2 - T) := by ring
    rw [htime] at hbits
    cases e with
    | arrival => simpa only [sat_parity_word] using hbits.1
    | departure => simpa only [sat_parity_word] using hbits.2
  · intro e
    cases e with
    | arrival =>
        have he := (hF.matchesEndBit_iff C .arrival).mp hEA
        simpa only [sat_parity_word] using he
    | departure =>
        have he := (hF.matchesEndBit_iff C .departure).mp hED
        simpa only [sat_parity_word] using he

theorem codeAt_implies_goodCode (C : Coding Pattern) (Δ : ℝ) (w : Word)
    {c T : ℝ} (h : CodeAt C Δ w c T) :
    sat .halfOpen (signal w) (goodCode C Δ) c := by
  refine ⟨h.first.busy_before c le_rfl h.first.start_lt,
    (h.first.marker_iff _).mpr h.tag, ?_, ?_, ?_⟩
  · apply (h.first.sampled_iff (matchesBits C)).mpr
    intro v hcv hvT hq
    apply ((h.first.at_later hcv hvT).matchesBits_iff C).mpr
    rw [decoder_at_sample C hq]
    have htime : (C.decode (T - c)).2 - (T - v) = v + ((C.decode (T - c)).2 - T) := by ring
    rw [htime]
    constructor <;> simpa only [sat_parity_word] using h.samples v hcv hvT hq _
  · apply (h.first.matchesEndBit_iff C .arrival).mpr
    simpa only [sat_parity_word] using h.ends .arrival
  · apply (h.first.matchesEndBit_iff C .departure).mpr
    simpa only [sat_parity_word] using h.ends .departure

theorem mod_two_eq_of_even_iff {a b : ℕ} (h : (a % 2 = 0 ↔ b % 2 = 0)) : a % 2 = b % 2 := by
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  omega

/-- Because counts are right-stable, parity agreement at rational delays
extends to every time in `[c, T]`. -/
theorem CodeAt.parities {C : Coding Pattern} {Δ : ℝ} {w : Word} {c T : ℝ}
    (h : CodeAt C Δ w c T) (v : ℝ) (hcv : c ≤ v) (hvT : v ≤ T) (e : Event) :
    count w e v % 2 = count (C.decode (T - c)).1 e
      (v + ((C.decode (T - c)).2 - T)) % 2 := by
  rcases hvT.eq_or_lt with rfl | hvT
  · have htime : v + ((C.decode (v - c)).2 - v) = (C.decode (v - c)).2 := by ring
    rw [htime]
    exact mod_two_eq_of_even_iff (h.ends e)
  · let δ := (C.decode (T - c)).2 - T
    obtain ⟨ε₁, hε₁, hs₁⟩ := (count_isClock w e).2 v
    obtain ⟨ε₂, hε₂, hs₂⟩ := (count_isClock (C.decode (T - c)).1 e).2 (v + δ)
    let b := min T (v + min ε₁ ε₂)
    have hvb : v < b := lt_min hvT (lt_add_of_pos_right _ (lt_min hε₁ hε₂))
    obtain ⟨q, hql, hqu⟩ := exists_rat_btwn (show v - c < b - c by linarith)
    let u : ℝ := c + q
    have hvu : v ≤ u := by dsimp [u]; linarith
    have hub : u < b := by dsimp [u]; linarith
    have huT : u < T := hub.trans_le (min_le_left _ _)
    have huε₁ : u < v + ε₁ := by
      have hh := min_le_right T (v + min ε₁ ε₂)
      have hh' := min_le_left ε₁ ε₂
      dsimp [b] at hub
      linarith
    have huε₂ : u + δ < (v + δ) + ε₂ := by
      have hh := min_le_right T (v + min ε₁ ε₂)
      have hh' := min_le_right ε₁ ε₂
      dsimp [b] at hub
      linarith
    have hsample := mod_two_eq_of_even_iff
      (h.samples u (hcv.trans hvu) huT ⟨q, by dsimp [u]; ring⟩ e)
    rw [hs₁ u hvu huε₁, hs₂ (u + δ) (by linarith) huε₂] at hsample
    exact hsample

end

end STL.ArbitraryDelayEncoding
