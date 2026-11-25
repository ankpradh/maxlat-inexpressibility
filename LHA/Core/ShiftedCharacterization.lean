module

public import Common.Queue

/-! # Equivalent count formulation of maximum latency -/

@[expose] public section

namespace LHA.Core

open Common.Queue
noncomputable section

theorem maxLat_iff_shifted_count
    (hδ : 0 ≤ δ) (hmono : Monotone (departures w)) :
    MaxLat w δ ↔
      ∀ t, 0 ≤ t → arrivals w t ≤ departures w (t + δ) := by
  constructor
  · intro h t ht
    obtain ⟨u, hu0, hdeadline, hcount⟩ := h t ht
    exact le_trans hcount (hmono hdeadline)
  · intro h t ht
    exact ⟨t + δ, add_nonneg ht hδ, le_rfl, h t ht⟩


end
end LHA.Core
