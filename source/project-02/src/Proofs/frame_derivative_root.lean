import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.frame_derivative_nonzero_at_root_reduced_basis_valuation (hC : valuation_trivial_on_base_reduced_basis_valuation) (hE : exists_derivation_unit_value) (hO : derivation_scaling_by_unit_value) (Φ : Frame k F)
    (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuation_alt_zero_maps_to_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨h_structure, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F h_structure Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.frame_derivative_and_K_identity (hC : valuation_trivial_on_base_reduced_basis_valuation) (hE : exists_derivation_unit_value) (hO : derivation_scaling_by_unit_value) (hK : frame_K_formula) (Φ : Frame k F)
    (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.to_fin_conversion (Φ.D z)) :=
  ⟨Φ.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hE hO P hz, hK k F Φ P z hz⟩

end bounded_height_framework.reduced_basis_valuation
