import Mathlib
import Proofs.adic_embedding_rigidity

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms

theorem set_property_holds (S : zeta_measure_structure) : conditional_main_property_a S := by
  intro h_intro_16 hE hC hA D U₀ generic_point_eq
  obtain ⟨sum_card_le_T, hcs⟩ := h_intro_16 D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ generic_point_eq
  obtain ⟨action_preserves_C, hca⟩ := hA D U₀ generic_point_eq
  refine ⟨cc + ce + action_preserves_C, fun y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 => ?_⟩
  obtain ⟨⟨𝔢, U, h_frobenius_defect_eq⟩, -, -, residue_map_decomp⟩ := hcs y opaque_X_property_from_group_data.1
  obtain ⟨N, hN, h_factorial_bound⟩ := hcc y hy k η opaque_X_property_from_group_data h_sum_nonneg_4
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 opaque_X_property_from_group_data h_sum_nonneg_4 h_frobenius_defect_eq.1
  obtain ⟨N'', big_ineq_result, hca_result⟩ := hca y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 U 𝔢 h_frobenius_defect_eq
  refine ⟨N * N' * N'', (residue_map_decomp 𝔢 U h_frobenius_defect_eq).2.2 N N' N'' hN hN' big_ineq_result, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_sum_nonneg_4.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_factorial_bound hN'le (by positivity) (pow_nonneg hX _)) hca_result (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
