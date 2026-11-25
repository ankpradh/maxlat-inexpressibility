module

public import STL.ArbitraryDelays.DenseCoding
public import STL.StrictWords

/-!
# The arbitrary-delay encoding for the `halfOpen` until convention

A guarded first-empty marker reads a fixed set of delays at the distance to
that marker. Rational-delay samples read one decoded finite word throughout
the busy interval. Soundness and completeness are proved in separate files.
-/

@[expose] public section

namespace STL.ArbitraryDelayEncoding

noncomputable section

open Common.Queue
open DelayCoding

attribute [local instance] Classical.propDecidable

def empty : Formula := .atom (fun x => x.1 = x.2)
def busy : Formula := .atom (fun x => x.2 < x.1)

def implication (φ ψ : Formula) : Formula := .neg (.and φ (.neg ψ))
def equivalence (φ ψ : Formula) : Formula :=
  .and (implication φ ψ) (implication ψ φ)
def always (φ : Formula) : Formula := .neg (.until Set.univ .top (.neg φ))
def rightClosure (φ : Formula) : Formula := .neg (.until (Set.Ioi 0) (.neg φ) .top)

@[simp] theorem sat_implication (s : Signal) (φ ψ : Formula) (t : ℝ) :
    sat .halfOpen s (implication φ ψ) t ↔
      (sat .halfOpen s φ t → sat .halfOpen s ψ t) := by
  simp [implication, sat]

@[simp] theorem sat_equivalence (s : Signal) (φ ψ : Formula) (t : ℝ) :
    sat .halfOpen s (equivalence φ ψ) t ↔
      (sat .halfOpen s φ t ↔ sat .halfOpen s ψ t) := by
  simp only [equivalence, sat, sat_implication]
  tauto

theorem sat_always (s : Signal) (φ : Formula) {t : ℝ} (ht : 0 ≤ t) :
    sat .halfOpen s (always φ) t ↔ ∀ u, t ≤ u → sat .halfOpen s φ u := by
  constructor
  · intro h u hu
    by_contra hn
    exact h ⟨u, ht.trans hu, hu, Set.mem_univ _, hn, fun _ _ _ => trivial⟩
  · intro h
    rintro ⟨u, _, hu, _, hn, _⟩
    exact hn (h u hu)

theorem sat_rightClosure (s : Signal) (φ : Formula) {t : ℝ} (ht : 0 ≤ t) :
    sat .halfOpen s (rightClosure φ) t ↔
      ∀ ε : ℝ, 0 < ε → ∃ u, t ≤ u ∧ u < t + ε ∧ sat .halfOpen s φ u := by
  constructor
  · intro h ε hε
    by_contra hn
    push Not at hn
    apply h
    refine ⟨t + ε, by linarith, by dsimp [witnessOrder]; linarith,
      by simp [Set.mem_Ioi, hε], trivial, ?_⟩
    intro v _ hv
    exact hn v hv.1 hv.2
  · intro h
    rintro ⟨u, _, _, hu, _, hleft⟩
    have htu : t < u := sub_pos.mp hu
    obtain ⟨v, hv, hvu, hφ⟩ := h (u - t) (sub_pos.mpr htu)
    exact (hleft v (ht.trans hv) ⟨hv, by linarith⟩) hφ

theorem busy_not_empty (s : Signal) (t : ℝ)
    (hb : sat .halfOpen s busy t) (he : sat .halfOpen s empty t) : False := by
  change (s t).2 < (s t).1 at hb
  change (s t).1 = (s t).2 at he
  linarith

@[simp] theorem sat_busy_word (w : Word) (t : ℝ) :
    sat .halfOpen (signal w) busy t ↔ count w .departure t < count w .arrival t := by
  simp [busy, signal, sat]

@[simp] theorem sat_empty_word (w : Word) (t : ℝ) :
    sat .halfOpen (signal w) empty t ↔ count w .arrival t = count w .departure t := by
  simp [empty, signal, sat]

structure FirstEmpty (s : Signal) (c T : ℝ) : Prop where
  start_nonneg : 0 ≤ c
  start_lt : c < T
  empty_at : sat .halfOpen s empty T
  busy_before : ∀ v, c ≤ v → v < T → sat .halfOpen s busy v

theorem FirstEmpty.at_later {s : Signal} {c T v : ℝ} (h : FirstEmpty s c T)
    (hcv : c ≤ v) (hvT : v < T) : FirstEmpty s v T :=
  ⟨h.start_nonneg.trans hcv, hvT, h.empty_at,
    fun u hvu huT => h.busy_before u (hcv.trans hvu) huT⟩

/-- A guarded marker has exactly one possible witness, the first empty time. -/
theorem FirstEmpty.until_iff {s : Signal} {c T : ℝ} (h : FirstEmpty s c T)
    (J : Set ℝ) (R : Formula)
    (hR : ∀ u, sat .halfOpen s R u → sat .halfOpen s empty u) :
    sat .halfOpen s (.until J busy R) c ↔ T - c ∈ J ∧ sat .halfOpen s R T := by
  constructor
  · rintro ⟨u, hu0, hcu, hJ, hRu, hleft⟩
    have hu : u = T := by
      rcases lt_trichotomy u T with huT | huT | hTu
      · exact False.elim (busy_not_empty s u (h.busy_before u hcu huT) (hR u hRu))
      · exact huT
      · exact False.elim (busy_not_empty s T
          (hleft T (h.start_nonneg.trans h.start_lt.le) ⟨h.start_lt.le, hTu⟩) h.empty_at)
    simpa only [hu] using And.intro hJ hRu
  · rintro ⟨hJ, hR⟩
    exact ⟨T, h.start_nonneg.trans h.start_lt.le, h.start_lt.le, hJ, hR,
      fun v _ hv => h.busy_before v hv.1 hv.2⟩

def marker (J : Set ℝ) : Formula := .until J busy empty

theorem FirstEmpty.marker_iff {s : Signal} {c T : ℝ} (h : FirstEmpty s c T)
    (J : Set ℝ) : sat .halfOpen s (marker J) c ↔ T - c ∈ J := by
  simpa only [marker, h.empty_at, and_true] using h.until_iff J empty (fun _ h => h)

def rationalDelays : Set ℝ := {x | ∃ q : ℚ, x = q}

def parity (e : Event) : Formula :=
  .atom (match e with | .arrival => evenArrival | .departure => evenDeparture)

@[simp] theorem sat_parity_word (w : Word) (e : Event) (t : ℝ) :
    sat .halfOpen (signal w) (parity e) t ↔ count w e t % 2 = 0 := by
  cases e <;> simp [parity, evenArrival, evenDeparture, sat, signal]

def bitSet (C : Coding Pattern) (e : Event) : Set ℝ :=
  {x | sat .halfOpen (signal (C.decode x).1) (parity e) ((C.decode x).2 - x)}

def endBitSet (C : Coding Pattern) (e : Event) : Set ℝ :=
  {x | sat .halfOpen (signal (C.decode x).1) (parity e) (C.decode x).2}

def tagSet (C : Coding Pattern) (Δ : ℝ) : Set ℝ :=
  {x | let P := C.decode x
       StrictValid P.1 ∧ MaximumLatency Δ P.1 ∧
         (∀ q ∈ P.1, q.1 ≤ P.2) ∧ FirstEmpty (signal P.1) (P.2 - x) P.2}

def matchesBits (C : Coding Pattern) : Formula :=
  .and (equivalence (parity .arrival) (marker (bitSet C .arrival)))
    (equivalence (parity .departure) (marker (bitSet C .departure)))

def matchesEndBit (C : Coding Pattern) (e : Event) : Formula :=
  equivalence (.until Set.univ busy (.and empty (parity e))) (marker (endBitSet C e))

def goodCode (C : Coding Pattern) (Δ : ℝ) : Formula :=
  .and busy (.and (marker (tagSet C Δ))
    (.and (.neg (.until rationalDelays busy (.and busy (.neg (matchesBits C)))))
      (.and (matchesEndBit C .arrival) (matchesEndBit C .departure))))

/-- The latency formula under the `halfOpen` until convention. -/
def latencyFormula (C : Coding Pattern) (Δ : ℝ) : Formula :=
  always (implication busy (rightClosure (goodCode C Δ)))

end

end STL.ArbitraryDelayEncoding
