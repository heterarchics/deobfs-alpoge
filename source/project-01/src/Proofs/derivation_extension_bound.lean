module

public import Proofs.height_bound_extension_compat
public import Proofs.derivation_valuation_tower_bound

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

public theorem derivation_extension_implies_main :
    derivation_ext_implies_main := by
  intro hE hH L' K' _ _ _ _ δ l hl F O h_discrete_val_ring hfin hδ h_param_32 h_inv_not_mem D hDF nonvanishing_log_representation x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, h_gaussian_2, obtain_extra, approximation_independence, h_obtained_12, h_compatibility, divisor_bound, h_last_component_13, last_component_6⟩ :=
    hE L' K' F O h_discrete_val_ring hfin D hDF nonvanishing_log_representation
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← h_gaussian_2]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 h_param_32
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_inv_not_mem
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ approximation_independence h_obtained_12 h_compatibility (divisor_bound.trans hδ) hl₁ hl₁' D₁ h_last_component_13 last_component_6
    (algebraMap K' K₁ x) hx₁
  rwa [obtain_extra, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end bounded_height_framework_2.gaussian_theta_transformations
