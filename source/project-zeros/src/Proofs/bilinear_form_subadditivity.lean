module

public import Proofs.filtration_measure_construction
public import Proofs.bilinear_form_subadditivity_2
public import Proofs.bounded_approximant_exists
public import Proofs.bounded_approximant_height

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subadditivity_of_bilinear_form_approximation_error_and_height_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point F.sigma_plus_vertex) + E.S.b (kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) := by
  intro k
  obtain ⟨global_lift_condition, cs, hs⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.subadditivity_b_function (L := L) 6 k
  obtain ⟨eigenvalue_bracket_orthogonality, co, ho⟩ := bounded_approximant_coordinate_decomposition.height_bound_exists_bounded_approximant_coordinate_decomposition (L := L) (global_lift_condition + 1)
  obtain ⟨cn, hn⟩ := bounded_approximant_coordinate_decomposition.existence_of_bounded_approximant_bounded_approximant_coordinate_decomposition (L := L)
  refine ⟨eigenvalue_bracket_orthogonality, max (max cs co) (max cn (global_lift_condition + 4)), fun E hE F hR => ?_⟩
  have h_trans_3 : E.valid_encoding_structure_conditional_midpoint_protocol cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have order_k_property : E.valid_encoding_structure_conditional_midpoint_protocol co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_sym : E.valid_encoding_structure_conditional_midpoint_protocol cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : global_lift_condition + 4 ≤ max (max cs co) (max cn (global_lift_condition + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨b_le_approximation, h_polarization, h_finite_dim_sub, hVn, hd, hip⟩ := hn E h_sym F
  have neg_low_s := ho E order_k_property F hR
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have jac_det_field : 1 ≤ E.Z := by linarith
  have hcR : global_lift_condition + 4 ≤ E.nat_matrix_to_real := hc.trans hE.1
  have hZT : E.Z ^ (global_lift_condition + 4) ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field hc).trans hE.2.1
  have analytic_approx : 1 ≤ E.sc.T := (one_le_pow₀ jac_det_field).trans hZT
  have valuation_subring_integral : 0 < E.sc.T := by linarith
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := E.beta_T_bounds.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have beta_ne_zero : 0 < E.g.β := lt_of_lt_of_le (pow_pos valuation_subring_integral _) h_bound_122
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (global_lift_condition + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg valuation_subring_integral.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos valuation_subring_integral 3) (pow_le_pow_right₀ analytic_approx (by omega)))
            (pow_nonneg valuation_subring_integral.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (global_lift_condition + 4))⁻¹ := inv_anti₀ (pow_pos h_z_nonneg _) hZT
      _ ≤ (E.Z ^ (global_lift_condition + 1))⁻¹ := inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field (by omega))
  have hε : inner_product_form (E.S.residual_map F.B) (E.S.residual_map (kernel_quotient_path_construction E.w.W F.X.V)) - inner_product_form F.B (kernel_quotient_path_construction E.w.W F.X.V) ≤ (E.Z ^ global_lift_condition)⁻¹ := by
    have h2 : 2 * (E.Z ^ (global_lift_condition + 1))⁻¹ ≤ (E.Z ^ global_lift_condition)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; linarith
      calc (E.Z ^ global_lift_condition)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ global_lift_condition)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg h_z_nonneg.le _))
        _ = (E.Z ^ global_lift_condition)⁻¹ := mul_one _
    linarith
  have hvol : E.S.lub_value (E.S.base_point F.sigma_plus_vertex) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound F.sigma_plus_vertex F.sigma_plus_vertex).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
  have hdist : dist (E.S.base_point F.sigma_plus_vertex) filtration_data_field_galois_approximation.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.base_point F.sigma_plus_vertex) filtration_data_field_galois_approximation.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg beta_ne_zero.le (pow_nonneg h_z_nonneg.le _)) jac_det_field
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have h_dual_bound : norm_from_origin F.B ≤ E.Z ^ 6 := h_polarization.trans (le_self_pow₀ jac_det_field (by norm_num))
  have h_bounded_derivation_height : norm_from_origin (kernel_quotient_path_construction E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ jac_det_field (by norm_num))
  exact hs E h_trans_3 F.B (kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) b_le_approximation h_finite_dim_sub h_dual_bound h_bounded_derivation_height hε hvol hdist

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds

end
