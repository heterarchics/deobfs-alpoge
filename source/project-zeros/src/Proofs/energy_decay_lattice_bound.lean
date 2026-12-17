module
public import Proofs.energy_decay_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace energy_decay_error_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p}


set_option maxHeartbeats 800000 in
theorem main_inequality_bound_energy_decay_error_bounds (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') +
      1000 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (1000 : ℝ) * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have inv_pos_bound : 0 < sc.T⁻¹ := inv_pos.mpr valuation_subring_integral
  have h_inv_t_le_one_2 : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ valuation_subring_integral.ne']
  have cast_expansion_eq : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := negative_power_bound_energy_decay_error_bounds analytic_approx (by norm_num)
  have h_zpow_nonneg : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg valuation_subring_integral.le _
  have jac_det_field := Q.h_structural_cond
  have h_z_nonneg : (0 : ℝ) < Q.combined_structural_conditions_analytic_coordinate_subalgebra := by linarith
  have one_le_exp_beta : 1 ≤ g.β := beta_at_least_one Q.D
  have beta_ne_zero : (0 : ℝ) < g.β := by linarith
  have pow_le_pow_bound : ∀ k : ℕ, k ≤ 1000 → Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ k ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le jac_det_field (by exact_mod_cast hk)
  have h_rpow_nonneg_7 : (0 : ℝ) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (1000 : ℝ) := Real.rpow_nonneg h_z_nonneg.le _
  have hZ2 : Q.combined_structural_conditions_analytic_coordinate_subalgebra ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 := by nlinarith
  have h_zsq_le_zcube : Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 h_z_nonneg.le]
  have cube_le_fourth : Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_zsq_le_zcube h_z_nonneg.le]
  obtain ⟨hy2, -, hu2⟩ := Q.ball_bounds
  have zmod_two_2 := Q.F_d_equals_f0.1
  have hy0 := norm_nonneg_normed_cone_structure_3 (S.residual_map (Q.xs Q.D.c₀))
  have hu0 := norm_nonneg_normed_cone_structure_3 (S.residual_map Q.u')
  have hF0 := norm_nonneg_normed_cone_structure_3 (S.field_access Q.D.theta_automorphic_forms.X)
  have poly_arg_vanishes : norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := sqrt_monotone_nonneg hy0 h_z_nonneg.le (by linarith)
  have h_matroid_basis : norm_from_origin (S.residual_map Q.u') ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := sqrt_monotone_nonneg hu0 h_z_nonneg.le (by linarith)
  have h_kernel_bound_2 : norm_from_origin (S.field_access Q.D.theta_automorphic_forms.X) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := sqrt_monotone_nonneg hF0 h_z_nonneg.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.ul_c0_eq_zero, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, v_bound_2, hpr, hx⟩ := Q.witt_congruence_2 Q.D.c₀
  have h_adic_bound := Q.D.height_squared_inequality (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ v_bound_2 hpr _ hx
  have h_lift_solution := Q.E.height_bound_with_swap Q.u' Q.swapped_valuation_cond
  have hyT : (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * sc.T⁻¹ :=
    mul_le_mul (by linarith) cast_expansion_eq h_zpow_nonneg (by linarith)
  have hu_basis : (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * sc.T⁻¹ :=
    mul_le_mul (by linarith) cast_expansion_eq h_zpow_nonneg (by linarith)
  have h_torus := mul_le_mul_of_nonneg_left h_inv_t_le_one_2 (by linarith : (0 : ℝ) ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra)
  have h_norm_bound_3 : norm_from_origin Q.iterate_D_from_D ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
    rw [(Q.iterate_preserves_invariants (S.residual_map Q.u')).1]
    exact sqrt_monotone_nonneg (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by nlinarith)
  have norm_iterate_bound : norm_from_origin Q.iterate_E_from_E ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
    rw [(Q.iterate_preserves_invariants (S.residual_map Q.u')).2.1]
    exact sqrt_monotone_nonneg (norm_nonneg_normed_cone_structure_3 _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.lattice_height_bound + sc.T⁻¹) with hδ | hδ
  · have hc1 := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation Q.iterate_D_from_D Q.iterate_E_from_E OnePoint.infty
    have norm_inv_two_complex_le_one := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 (Q.iterate_D_from_D.support_pair OnePoint.infty) (Q.iterate_E_from_E.support_pair OnePoint.infty))).2
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at norm_inv_two_complex_le_one
    have hc3 := mul_le_mul h_norm_bound_3 norm_iterate_bound (norm_nonneg_normed_cone_structure_3 _) (by linarith)
    have h_c_sq_bound := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u'))).1
    have h_applied_6 := mul_le_mul poly_arg_vanishes h_matroid_basis hu0 h_z_nonneg.le
    have h_c6_eq : (1 : ℝ) ≤ (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have h_cost_monotone := mul_le_mul_of_nonneg_left h_c6_eq (mul_nonneg (by norm_num) h_rpow_nonneg_7 : (0 : ℝ) ≤ 1000 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (1000 : ℝ))
    have h_iterate_ge_two := pow_le_pow_bound 2 (by norm_num)
    linarith
  obtain ⟨δ, h_delta_pow_le_bound⟩ : ∃ d : ℝ, d = Q.lattice_height_bound + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← h_delta_pow_le_bound] at hδ ⊢
  have h_siegel_exists := Q.nonneg_7
  have h_delta_nonneg_3 : 0 < δ := by rw [h_delta_pow_le_bound]; linarith
  have h_delta_in_prime : Q.lattice_height_bound ≤ δ := by rw [h_delta_pow_le_bound]; linarith
  have delta_times_t_eq_zero : sc.T⁻¹ ≤ δ := by rw [h_delta_pow_le_bound]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have norm_inv_two_real_le_one : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt h_delta_nonneg_3.le
  have hr1 : r ≤ 1 := by nlinarith only [norm_inv_two_real_le_one, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [norm_inv_two_real_le_one, hr1, hr0]
  have h_degree_eq : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge h_delta_nonneg_3 hδ.le (by norm_num)
  have h_cc_nonzero : 0 < g.η := g.h_eta_pos_4
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have h_remainder_6 : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_eta_support : 1 ≤ g.η * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
    have h := mul_le_mul_of_nonneg_left Q.eta_bound_6 h_cc_nonzero.le
    rwa [mul_inv_cancel₀ h_cc_nonzero.ne'] at h
  have h_pow_ne_zero : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.eta_le_s_neg_three] : (0 : ℝ) ≤ 1 - g.η)]
  have is_homogeneous : 1 ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * (1 - e) := by linarith [mul_le_mul_of_nonneg_left h_pow_ne_zero h_z_nonneg.le]
  have h_lam_nonneg : 0 < 1 - e := by nlinarith only [is_homogeneous, h_z_nonneg]
  obtain ⟨polynomial_growth_closure, rho_def_proof⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_rho_ge_one_2 : 1 ≤ polynomial_growth_closure := by rw [rho_def_proof]; exact one_le_pow₀ hP1
  have q_pow_le := Q.pow_le.2
  have h_nonneg_18 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, h_det_eq_2⟩ : ∃ x : ℝ, x = polynomial_growth_closure * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [h_det_eq_2]; exact one_le_mul_of_one_le_of_one_le h_rho_ge_one_2 one_le_exp_beta
  have omega1_relation : 0 ≤ M := by linarith
  have h_normalization_spec : g.β ≤ M := by rw [h_det_eq_2]; exact le_mul_of_one_le_left beta_ne_zero.le h_rho_ge_one_2
  have pullback_submodule_prop : energy_decay_factor Q = (1 - e) * M := by unfold energy_decay_factor; rw [← hed, ← rho_def_proof, h_det_eq_2]
  have integrality_under_hasse_derivative_property : sign_at_real_places Q = e * (polynomial_growth_closure * Q.D.lo) := by unfold sign_at_real_places; rw [← hed, ← rho_def_proof]
  have h_eps_pos : 0 < energy_decay_factor Q := by rw [pullback_submodule_prop]; exact mul_pos h_lam_nonneg (by linarith)
  have h_epsilon_bound_3 : energy_decay_factor Q ≤ M := by rw [pullback_submodule_prop]; exact mul_le_of_le_one_left omega1_relation (by linarith)
  have h_m_le : M ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * energy_decay_factor Q := by rw [pullback_submodule_prop]; linarith [mul_le_mul_of_nonneg_right is_homogeneous omega1_relation]
  have h_bound_70 : Q.D.lo ≤ g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra := Q.D.lo_le.trans Q.times_exp_le_beta_T_sq.1
  have h_lo_nonneg_2 : 0 < Q.D.lo := by linarith [Q.D.lower_endpoint_bound]
  have h_card_nonneg_3 : 0 ≤ sign_at_real_places Q := by rw [integrality_under_hasse_derivative_property]; exact mul_nonneg he0.le (mul_nonneg (by linarith) h_lo_nonneg_2.le)
  have h_cardinality_bound_3 : sign_at_real_places Q ≤ M * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
    rw [integrality_under_hasse_derivative_property]
    have a := mul_le_mul_of_nonneg_left h_bound_70 (by linarith : (0 : ℝ) ≤ polynomial_growth_closure)
    have b : 0 ≤ polynomial_growth_closure * Q.D.lo := mul_nonneg (by linarith) h_lo_nonneg_2.le
    have c := mul_le_of_le_one_left b he1
    rw [h_det_eq_2]; linarith
  have cardinality_bound_4 : sign_at_real_places Q ≤ M * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 :=
    h_cardinality_bound_3.trans (mul_le_mul_of_nonneg_left (hZ2.trans h_zsq_le_zcube) omega1_relation)
  have h_t_le_sq : sc.T ^ (-20 : ℤ) ≤ δ := (negative_power_bound_energy_decay_error_bounds analytic_approx (by norm_num)).trans delta_times_t_eq_zero
  have h_t_sq_ge_9 : sc.T ^ (-9 : ℤ) ≤ δ := (negative_power_bound_energy_decay_error_bounds analytic_approx (by norm_num)).trans delta_times_t_eq_zero
  have h_zpow_nonneg_3 : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg valuation_subring_integral.le _
  have h_zpow_nonneg_2 : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg valuation_subring_integral.le _
  have d_def_2 : Q.D.o ≤ 20 * g.β * δ := by
    unfold lattice_search_data.o; exact mul_le_mul_of_nonneg_left h_t_le_sq (by linarith)
  have order_k_property : Q.E.o ≤ 20 * g.β * δ := by
    unfold lattice_search_data.o; exact mul_le_mul_of_nonneg_left h_t_le_sq (by linarith)
  have do_nonzero : 0 ≤ Q.D.o := by unfold lattice_search_data.o; exact mul_nonneg (by linarith) h_zpow_nonneg_3
  have q_e_o_nonneg : 0 ≤ Q.E.o := by unfold lattice_search_data.o; exact mul_nonneg (by linarith) h_zpow_nonneg_3
  have tolerance_bound : Q.D.tolerance_epsilon ≤ 4 * δ := by
    unfold lattice_search_data.tolerance_epsilon; exact mul_le_mul_of_nonneg_left h_t_sq_ge_9 (by norm_num)
  have h_eps_le_delta : Q.E.tolerance_epsilon ≤ 4 * δ := by
    unfold lattice_search_data.tolerance_epsilon; exact mul_le_mul_of_nonneg_left h_t_sq_ge_9 (by norm_num)
  have h_tol_nonneg : 0 ≤ Q.D.tolerance_epsilon := by unfold lattice_search_data.tolerance_epsilon; exact mul_nonneg (by norm_num) h_zpow_nonneg_2
  have h_eq_image : scaled_count_bound Q ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * δ := by
    unfold scaled_count_bound; exact hyT.trans (mul_le_mul_of_nonneg_left delta_times_t_eq_zero (by linarith))
  have error_term_bound : composite_error_term_energy_decay_error_bounds Q ≤ 23 * M * Q.combined_structural_conditions_analytic_coordinate_subalgebra * δ := by
    unfold composite_error_term_energy_decay_error_bounds
    rw [← rho_def_proof]
    have hX : Q.D.o + Q.D.lo * Q.lattice_height_bound + g.β * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra * δ := by
      have a := mul_le_mul h_bound_70 h_delta_in_prime h_siegel_exists (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
      have b : g.β * ((norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left delta_times_t_eq_zero (by linarith))) beta_ne_zero.le
      have c := mul_le_mul_of_nonneg_left jac_det_field (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ polynomial_growth_closure)
    rw [h_det_eq_2]; linarith
  have equiv_left_ne_zero : extended_error_bound Q ≤ 27 * M * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * δ := by
    unfold extended_error_bound
    have a := mul_le_mul h_cardinality_bound_3 h_kernel_bound_2 hF0 (mul_nonneg omega1_relation h_z_nonneg.le)
    have b := mul_le_mul a tolerance_bound h_tol_nonneg (mul_nonneg (mul_nonneg omega1_relation h_z_nonneg.le) h_z_nonneg.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have surj_witness_3 : spectral_radius_estimate Q ≤ 6 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * r := by
    unfold spectral_radius_estimate
    have h_key_result_3 := Q.E.theta_automorphic_forms.beta_le_complexity
    have h_sup_nonneg : 0 < Q.E.theta_automorphic_forms.scaled_power_matrix := by linarith
    have hi_nonneg : 0 ≤ Q.E.hi := by linarith [Q.E.lower_endpoint_bound, Q.E.lo_le]
    have h_log_height_nonneg_4 : 0 ≤ Q.E.hi * Q.lattice_height_bound + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg hi_nonneg h_siegel_exists) (mul_nonneg (mul_nonneg beta_ne_zero.le (sq_nonneg _)) h_zpow_nonneg)
    have h_witness_59 : Q.E.hi * Q.lattice_height_bound + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * δ := by
      have a := mul_le_mul Q.times_exp_le_beta_T_sq.2 h_delta_in_prime h_siegel_exists (mul_nonneg beta_ne_zero.le h_z_nonneg.le)
      have b := mul_le_mul_of_nonneg_left (quadratic_times_negative_power_bound analytic_approx) beta_ne_zero.le
      have choice_a_n1_bound := mul_le_mul_of_nonneg_left delta_times_t_eq_zero beta_ne_zero.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (jac_det_field.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have unit_p_val_bound : 2 * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.theta_automorphic_forms.scaled_power_matrix * (Q.E.hi * Q.lattice_height_bound + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold lattice_search_data.residual_bound_expression
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) h_log_height_nonneg_4
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have opaque_X_property_from_group_data : 2 * Q.E.theta_automorphic_forms.scaled_power_matrix * (Q.E.hi * Q.lattice_height_bound + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * r * Q.E.theta_automorphic_forms.scaled_power_matrix) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left h_witness_59 (by linarith : (0 : ℝ) ≤ 2 * Q.E.theta_automorphic_forms.scaled_power_matrix)
      have b := mul_le_mul_of_nonneg_left h_key_result_3 (by positivity : (0 : ℝ) ≤ 4 * Q.E.theta_automorphic_forms.scaled_power_matrix * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * δ)
      have e : (2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * r * Q.E.theta_automorphic_forms.scaled_power_matrix) ^ 2 = 4 * Q.E.theta_automorphic_forms.scaled_power_matrix * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * δ * Q.E.theta_automorphic_forms.scaled_power_matrix := by
        rw [← norm_inv_two_real_le_one]; ring
      linarith
    have hsq : √(2 * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k : ℝ)) ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * r * Q.E.theta_automorphic_forms.scaled_power_matrix :=
      (Real.sqrt_le_sqrt (unit_p_val_bound.trans opaque_X_property_from_group_data)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_z_nonneg.le) hr0) h_sup_nonneg.le))
    have log_height_division_bound : √(2 * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k : ℝ)) / Q.E.theta_automorphic_forms.scaled_power_matrix ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * r := by
      rw [div_le_iff₀ h_sup_nonneg]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right jac_det_field hr0
    linarith
  have h_exp_inequality_2 : energy_decay_factor Q ^ 2 * scaled_count_bound Q + 2 * energy_decay_factor Q * extended_error_bound Q ≤ (11 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * r * energy_decay_factor Q) ^ 2 := by
    have hε0 := h_eps_pos.le
    have a := mul_le_mul_of_nonneg_left h_eq_image (sq_nonneg (energy_decay_factor Q))
    have b := mul_le_mul_of_nonneg_left equiv_left_ne_zero (by linarith : 0 ≤ 2 * energy_decay_factor Q)
    have c := mul_le_mul_of_nonneg_left h_m_le (by positivity : (0 : ℝ) ≤ 2 * energy_decay_factor Q * 27 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * energy_decay_factor Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans h_zsq_le_zcube).trans cube_le_fourth) hq
    have d2 := mul_le_mul_of_nonneg_right cube_le_fourth hq
    have d3 : (0 : ℝ) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * (δ * energy_decay_factor Q ^ 2) := by positivity
    have e : (11 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * r * energy_decay_factor Q) ^ 2 = 121 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * (δ * energy_decay_factor Q ^ 2)) := by rw [← norm_inv_two_real_le_one]; ring
    linarith
  have half_pow_sq : √(energy_decay_factor Q ^ 2 * scaled_count_bound Q + 2 * energy_decay_factor Q * extended_error_bound Q) ≤ 11 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 * r * energy_decay_factor Q :=
    (Real.sqrt_le_sqrt h_exp_inequality_2).trans_eq (Real.sqrt_sq (by positivity))
  have reduce_polynomial_identity_to_S := pair_evaluation_lower_bound_one_step Q hb
  have t1 : sign_at_real_places Q * Q.lattice_height_bound ≤ M * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * r :=
    mul_le_mul cardinality_bound_4 (h_delta_in_prime.trans hδr) h_siegel_exists (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * r) := by
    have a := mul_le_mul q_pow_le order_k_property q_e_o_nonneg (by positivity)
    have b := mul_le_mul h_normalization_spec hδr h_delta_nonneg_3.le omega1_relation
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3)
    linarith
  have hA : sign_at_real_places Q * norm_from_origin (S.field_access Q.D.theta_automorphic_forms.X) + energy_decay_factor Q * norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ≤ 2 * M * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 2 := by
    have a := mul_le_mul h_cardinality_bound_3 h_kernel_bound_2 hF0 (mul_nonneg omega1_relation h_z_nonneg.le)
    have b := mul_le_mul h_epsilon_bound_3 poly_arg_vanishes hy0 omega1_relation
    have c := mul_le_mul_of_nonneg_left hZ2 omega1_relation
    linarith
  have h_poly_coeff_nonneg : 0 ≤ sign_at_real_places Q * norm_from_origin (S.field_access Q.D.theta_automorphic_forms.X) + energy_decay_factor Q * norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg h_card_nonneg_3 hF0) (mul_nonneg h_eps_pos.le hy0)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul surj_witness_3 hA h_poly_coeff_nonneg (by positivity : (0 : ℝ) ≤ 6 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * r)
  have symplectic_action_implies_matrix_en := mul_le_mul norm_iterate_bound half_pow_sq (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra)
  have u1 := mul_le_mul_of_nonneg_right h_m_le (by positivity : (0 : ℝ) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * r)
  have primrec_snd_unpair := mul_le_mul_of_nonneg_right cube_le_fourth (mul_nonneg hr0 h_eps_pos.le)
  have key : energy_decay_factor Q * inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ energy_decay_factor Q * (inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + 88 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 4 * r)) := by
    linarith only [reduce_polynomial_identity_to_S, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, u1, primrec_snd_unpair]
  have hfin := le_of_mul_le_mul_left key h_eps_pos
  have f1 := mul_le_mul (pow_le_pow_bound 4 (by norm_num)) h_degree_eq hr0 h_rpow_nonneg_7
  have f2 : (0 : ℝ) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg h_rpow_nonneg_7 (Real.rpow_nonneg h_delta_nonneg_3.le _)
  linarith only [hfin, f1, f2]

end energy_decay_error_bounds

theorem uniform_constant_exists_lattice_approximation_and_height_bounds_2 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ext_group_action_structure w.toExt)
    (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p) (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + K * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ reindexed_Q _ C _ _ cp p S Q hb
  exact energy_decay_error_bounds.main_inequality_bound_energy_decay_error_bounds Q hb

end spectral_character_approximation.lattice_approximation_and_height_bounds
