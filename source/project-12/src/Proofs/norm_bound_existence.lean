import Proofs.eighth_power_conjecture_variants
import Proofs.multi_function_approx_bound

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem main_theorem_2 : choice_flat_bound := by
  intro K F _ _ _ _ _ _ D a la h2 hR v j k k' m hm boolean_component_weight hj hA hB h12 im_lower_bound_relaxation v0
  haveI := hR.field_is
  obtain ⟨C, hx, hz, hp, hz', comp_eq_x⟩ := hR.exists_constants_matching_data h2
  rcases le_or_gt ‖v‖ m with hvm | hvm
  · refine ⟨0, Le_implies_valuation_le ?_⟩
    rw [map_zero, zero_mul, zero_mul, sub_zero]
    exact ((hR.1.le 0 2).2.Le_one_valuation_le_one).trans ((one_le_div (norm_pos_iff.2 v0)).2 hvm)
  have hv1 := boolean_component_weight.le
  have hj1 : ‖j‖ ≤ 1 := hj.trans hv1
  have hT : ∀ (R : data_struct K (a 1)) x, R.ρ x (twentieth_root_of_J K (a 1)) ≠ 0 := fun R x e =>
    R.theta_diff_in_valuation_subring x (by rw [e]; exact (R.G x).C.zero_mem)
  have hA' : cross_pair_norm ((C.z - 1) ^ 2 + unit_ball_embedding j hj1 * (C.z - 1) - (unit_ball_embedding v hv1 * (1 + twentieth_root_of_J K (a 1))) ^ 2) <
      cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) ^ 2 := by
    rw [norm_of_unit_ball_embedding]
    have e : (((C.z - 1) ^ 2 + unit_ball_embedding j hj1 * (C.z - 1) - (unit_ball_embedding v hv1 * (1 + twentieth_root_of_J K (a 1))) ^ 2 : unit_ball_subring_valuation_derivation_core K (a 1)) : F) =
        element_a2_minus_one a ^ 2 + algebraMap K F j * element_a2_minus_one a - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [element_a2_minus_one, ← hz]; push_cast [algebra_map_compatibility_valuation_derivation_core, coercion_of_T_equals_t]; all_goals ring
    exact (congrArg (valuation_lt_r K (a 1)) e).trans_lt (Lt_relation.valuation_lt_r h2 (pow_pos (norm_pos_iff.2 v0) 2) hA)
  have hB' : cross_pair_norm ((C.x - twentieth_root_of_J K (a 1)) ^ 2 + unit_ball_embedding j hj1 * (C.x - twentieth_root_of_J K (a 1)) * twentieth_root_of_J K (a 1) -
      (unit_ball_embedding v hv1 * (1 + twentieth_root_of_J K (a 1))) ^ 2) < cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) ^ 2 := by
    rw [norm_of_unit_ball_embedding]
    have e : (((C.x - twentieth_root_of_J K (a 1)) ^ 2 + unit_ball_embedding j hj1 * (C.x - twentieth_root_of_J K (a 1)) * twentieth_root_of_J K (a 1) -
        (unit_ball_embedding v hv1 * (1 + twentieth_root_of_J K (a 1))) ^ 2 : unit_ball_subring_valuation_derivation_core K (a 1)) : F) =
        element_a0_minus_a1 a ^ 2 + algebraMap K F j * element_a0_minus_a1 a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2 := by
      rw [element_a0_minus_a1, ← hx]; push_cast [algebra_map_compatibility_valuation_derivation_core, coercion_of_T_equals_t]; all_goals ring
    exact (congrArg (valuation_lt_r K (a 1)) e).trans_lt (Lt_relation.valuation_lt_r h2 (pow_pos (norm_pos_iff.2 v0) 2) hB)
  have exists_lift_with_decomposition : cross_pair_norm ((unit_ball_embedding v hv1 * (1 + twentieth_root_of_J K (a 1))) ^ 2 : unit_ball_subring_valuation_derivation_core K (a 1)) ≤ cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) ^ 2 := by
    rw [norm_pow_valuation_derivation_core]; exact pow_le_pow_left₀ (norm_nonneg_valuation_derivation_core _) (valuation_mul_le_left _ _) 2
  have index_bound : cross_pair_norm (unit_ball_embedding j hj1 : unit_ball_subring_valuation_derivation_core K (a 1)) ≤ cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) := by rw [norm_of_unit_ball_embedding, norm_of_unit_ball_embedding]; exact hj
  have eta_to_fourth : cross_pair_norm (C.z - 1) ≤ cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) := valuation_bound_quadratic index_bound exists_lift_with_decomposition hA' (norm_nonneg_valuation_derivation_core _)
  have h_nonneg_le : cross_pair_norm (C.x - twentieth_root_of_J K (a 1)) ≤ cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) :=
    valuation_bound_quadratic (f := C.x - twentieth_root_of_J K (a 1)) (c := unit_ball_embedding j hj1 * twentieth_root_of_J K (a 1)) (w := (unit_ball_embedding v hv1 * (1 + twentieth_root_of_J K (a 1))) ^ 2)
      ((valuation_mul_le_left _ _).trans index_bound) exists_lift_with_decomposition ((congrArg cross_pair_norm (by ring)).trans_lt hB') (norm_nonneg_valuation_derivation_core _)
  have admissible_lt_one : cross_pair_norm (unit_ball_embedding v hv1 : unit_ball_subring_valuation_derivation_core K (a 1)) < 1 := by rw [norm_of_unit_ball_embedding]; exact boolean_component_weight
  have evaluation_invariant_under_group_action_kth_power_subalgebra_gal : ∀ (R : data_struct K (a 1)) x, R.ρ x C.x = R.ρ x (twentieth_root_of_J K (a 1)) := fun R x =>
    sub_eq_zero.1 (by rw [← map_sub]; exact R.z (h_nonneg_le.trans_lt admissible_lt_one) x)
  have rho_vanishes : ∀ (R : data_struct K (a 1)) x, R.ρ x C.z = 1 := fun R x => by
    have := R.z (eta_to_fourth.trans_lt admissible_lt_one) x
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
  have admissible_eq_one : cross_pair_norm (C.x * twentieth_root_of_J K (a 1)) = 1 := by
    have := C.unit_mul_preserves_order (u := C.x * twentieth_root_of_J K (a 1)) (g := 1) (fun R x => by
      rw [map_mul, evaluation_invariant_under_group_action_kth_power_subalgebra_gal]; exact mul_ne_zero (hT R x) (hT R x))
    rwa [mul_one, norm_of_one] at this
  have nz : cross_pair_norm C.z = 1 := by
    have := C.unit_mul_preserves_order (u := C.z) (g := 1) (fun R x => by rw [rho_vanishes]; exact one_ne_zero)
    rwa [mul_one, norm_of_one] at this
  have product_le_c_m_sq_both_le_m : ‖k‖ ≤ 1 := by
    have b : valuation_lt_r K (a 1) (algebraMap K F k * (a 0 * a 1)) ≤ 1 := by
      have e : algebraMap K F k * (a 0 * a 1) =
          matrix_entry_ratio D a la 0 1 - (matrix_entry_ratio D a la 0 1 - algebraMap K F k * a 0 * a 1) := by ring
      rw [e]
      exact valuation_sub_le_valuation_derivation_core (hR.1.le 0 1).2.Le_one_valuation_le_one ((h12.Le_valuation_le_max_r_zero h2).trans (max_le (hvm.trans boolean_component_weight).le zero_le_one))
    rw [embed_equivariant] at b
    have e2 : valuation_lt_r K (a 1) (a 0 * a 1) = 1 := by rw [← hx]; exact admissible_eq_one
    rw [e2, mul_one] at b
    exact b
  have k_norm_le_one : ‖k'‖ ≤ 1 := by
    have b : valuation_lt_r K (a 1) (algebraMap K F k' * a 2) ≤ 1 := by
      have e : algebraMap K F k' * a 2 = matrix_entry_ratio D a la 2 3 - (matrix_entry_ratio D a la 2 3 - algebraMap K F k' * a 2) := by ring
      rw [e]
      exact valuation_sub_le_valuation_derivation_core (hR.1.le 2 3).2.Le_one_valuation_le_one ((im_lower_bound_relaxation.Le_valuation_le_max_r_zero h2).trans (max_le (hvm.trans boolean_component_weight).le zero_le_one))
    rw [embed_equivariant] at b
    have e2 : valuation_lt_r K (a 1) (a 2) = 1 := by rw [← hz]; exact nz
    rw [e2, mul_one] at b
    exact b
  have h_nonneg_admissible_bound : cross_pair_norm (twentieth_root_of_J K (a 1) * C.x' - C.x * C.t' - unit_ball_embedding k product_le_c_m_sq_both_le_m * C.x * twentieth_root_of_J K (a 1)) ≤ m := by
    have e : ((twentieth_root_of_J K (a 1) * C.x' - C.x * C.t' - unit_ball_embedding k product_le_c_m_sq_both_le_m * C.x * twentieth_root_of_J K (a 1) : unit_ball_subring_valuation_derivation_core K (a 1)) : F) =
        matrix_entry_ratio D a la 0 1 - algebraMap K F k * a 0 * a 1 := by
      rw [← comp_eq_x, ← hx]; push_cast [algebra_map_compatibility_valuation_derivation_core, coercion_of_T_equals_t]; all_goals ring
    exact (congrArg (valuation_lt_r K (a 1)) e).trans_le ((h12.Le_valuation_le_max_r_zero h2).trans (max_le le_rfl hm.le))
  have h_admissible_bound_2 : cross_pair_norm (C.z' - unit_ball_embedding k' k_norm_le_one * C.z) ≤ m := by
    have e : ((C.z' - unit_ball_embedding k' k_norm_le_one * C.z : unit_ball_subring_valuation_derivation_core K (a 1)) : F) = matrix_entry_ratio D a la 2 3 - algebraMap K F k' * a 2 := by
      rw [← hz', ← hz]; push_cast [algebra_map_compatibility_valuation_derivation_core]; all_goals ring
    exact (congrArg (valuation_lt_r K (a 1)) e).trans_le ((im_lower_bound_relaxation.Le_valuation_le_max_r_zero h2).trans (max_le le_rfl hm.le))
  obtain ⟨γ, h_left_kernel, hγ⟩ := C.approximation_bound_exists_multi_function_approximation (unit_ball_embedding_is_integral v hv1) (unit_ball_embedding_is_integral j hj1) (unit_ball_embedding_is_integral k product_le_c_m_sq_both_le_m) (unit_ball_embedding_is_integral k' k_norm_le_one)
    (ne_zero_of_norm_pos (by rw [norm_of_unit_ball_embedding]; exact norm_pos_iff.2 v0)) index_bound hm.le hA' hB' h_nonneg_admissible_bound h_admissible_bound_2
  obtain ⟨h_gamma_nonneg, h_diag_bound⟩ := h_left_kernel
  refine ⟨h_gamma_nonneg + k - k', Le_implies_valuation_le ?_⟩
  rw [norm_of_unit_ball_embedding] at hγ
  have e : ((C.p - (γ + unit_ball_embedding k product_le_c_m_sq_both_le_m - unit_ball_embedding k' k_norm_le_one) * C.x * C.z : unit_ball_subring_valuation_derivation_core K (a 1)) : F) =
      matrix_entry_ratio D a la 0 2 - algebraMap K F (h_gamma_nonneg + k - k') * a 0 * a 2 := by
    rw [← hp, ← hx, ← hz]; push_cast [algebra_map_compatibility_valuation_derivation_core, h_diag_bound, map_add, map_sub]; all_goals ring
  rw [← e]
  exact hγ

end bounded_height_framework.valuation_derivation_core
