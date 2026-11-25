module

public import STL.Continuous

/-! Translation from the `halfOpen` until convention to the `strict` one. -/

@[expose] public section

namespace STL.UntilTranslation

noncomputable section

def disjunction (φ ψ : Formula) : Formula := .neg (.and (.neg φ) (.neg ψ))

@[simp] theorem sat_disjunction (c : UntilConvention) (s : Signal) (φ ψ : Formula) (t : ℝ) :
    sat c s (disjunction φ ψ) t ↔ sat c s φ t ∨ sat c s ψ t := by
  simp only [disjunction, sat]
  tauto

def halfOpenToStrict : Formula → Formula
  | .atom p => .atom p
  | .top => .top
  | .neg φ => .neg (halfOpenToStrict φ)
  | .and φ ψ => .and (halfOpenToStrict φ) (halfOpenToStrict ψ)
  | .until I φ ψ =>
      disjunction
        (.and (.atom (fun _ => 0 ∈ I)) (halfOpenToStrict ψ))
        (.and (halfOpenToStrict φ) (.until I (halfOpenToStrict φ) (halfOpenToStrict ψ)))

theorem halfOpenToStrict_correct (s : Signal) (φ : Formula) :
    ∀ t, 0 ≤ t → (sat .strict s (halfOpenToStrict φ) t ↔ sat .halfOpen s φ t) := by
  induction φ with
  | atom p => intro t _; rfl
  | top => intro t _; rfl
  | neg φ ih => intro t ht; exact not_congr (ih t ht)
  | and φ ψ ihφ ihψ => intro t ht; exact and_congr (ihφ t ht) (ihψ t ht)
  | «until» I φ ψ ihφ ihψ =>
      intro t ht
      rw [halfOpenToStrict, sat_disjunction]
      constructor
      · rintro (⟨hzero, hψ⟩ | ⟨hφ, u, hu, htu, hI, hψ, hleft⟩)
        · refine ⟨t, ht, le_rfl, ?_, (ihψ t ht).mp hψ, ?_⟩
          · simpa only [sat, sub_self] using hzero
          · intro v _ hv
            exact False.elim (not_lt_of_ge hv.1 hv.2)
        · refine ⟨u, hu, htu.le, hI, (ihψ u hu).mp hψ, ?_⟩
          intro v hv hvint
          rcases hvint.1.eq_or_lt with rfl | htv
          · exact (ihφ t ht).mp hφ
          · exact (ihφ v hv).mp (hleft v hv ⟨htv, hvint.2⟩)
      · rintro ⟨u, hu, htu, hI, hψ, hleft⟩
        rcases htu.eq_or_lt with heq | htu
        · subst u
          left
          exact ⟨by simpa [sat] using hI, (ihψ t ht).mpr hψ⟩
        · right
          refine ⟨(ihφ t ht).mpr (hleft t ht ⟨le_rfl, htu⟩),
            u, hu, htu, hI, (ihψ u hu).mpr hψ, ?_⟩
          intro v hv hvint
          exact (ihφ v hv).mpr (hleft v hv ⟨hvint.1.le, hvint.2⟩)

end

end STL.UntilTranslation
