module
public import Proofs.diagram_norm_radius_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}

theorem step_at_most_is_top {k : ℕ} (D : matrix_step_function_data_structure M k) {a : ℝ} (ha : a ≤ -(D.is_real_vector : ℝ)) : D.prime_power_vanishing.step a = integral_element_structure.const ⊤ := by
  show D.make_bound_element (D.property_R_monotone_with_params a) = integral_element_structure.const ⊤
  have hc : ⌈a⌉ ≤ -(D.is_real_vector : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.is_real_vector < D.property_R_monotone_with_params a := by unfold matrix_step_function_data_structure.property_R_monotone_with_params; omega
  apply integral_element_structure.ext
  funext e'
  rw [integral_element_structure.const_top_eval]
  exact D.diag_eq_top_when_large hi e'

theorem step_above_is_bottom {k : ℕ} (D : matrix_step_function_data_structure M k) {a : ℝ} (ha : (D.is_real_vector : ℝ) < a) : D.prime_power_vanishing.step a = integral_element_structure.const ⊥ := by
  show D.make_bound_element (D.property_R_monotone_with_params a) = integral_element_structure.const ⊥
  have hc : (D.is_real_vector : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.property_R_monotone_with_params a = 0 := by unfold matrix_step_function_data_structure.property_R_monotone_with_params; omega
  rw [hi]
  apply integral_element_structure.ext
  funext e'
  rw [integral_element_structure.const_bot_eval_is_bot]
  exact D.diag_zero_eq_bot e'

theorem basis_bound_le_one (hM : M.lift_sum_formula = 1) (𝔟 : integral_element_structure M) : 𝔟.rank_in_subset ≤ 1 := by
  rw [← 𝔟.norm_of_eq_step_size (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc _ ≤ finite_strict_complete_distance.theta_log_map (⊤ : M.Sub Unit) := finite_strict_complete_distance.val_strictMono_x.monotone le_top
    _ = 1 := by rw [finite_strict_complete_distance.rank_top_formula, hM]; simp

end additive_combinatorics_sieve.Field
