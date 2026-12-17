module

public import Proofs.combined_shifted_map_entropy
public import Proofs.split_evaluation_map
public import Proofs.bilinear_form_subadditivity_2
public import Proofs.energy_residual_bounds
public import Proofs.option_indexed_family
public import Proofs.pairwise_height_lower_bound
public import Proofs.sieve_transfer_bound
public import Proofs.lattice_pairing_reduction
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.reduction_map_commutes
public import Proofs.galois_field_decomposition
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.kernel_equivariance_local
public import Proofs.continuous_lub_selection
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem sieve_approximation_error_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : bounded_measurable_function L) (k₁ : κ), E.parameter_size_constraints_complexity_degree_bounds m a q →
      E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (t.toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (t.toNNReal • E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure (E.P ^ r) X full_theorem_hypotheses_bundle)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.sieve_map_definition a q (X k₁)) (E.S.base_point (t.toNNReal • E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure (E.P ^ r) X full_theorem_hypotheses_bundle)) := by
  intro infinite_place_coefficient_data k
  obtain ⟨k', c₁, ball_bounded_prop⟩ := b_function_triangle_inequality (L := L) (infinite_place_coefficient_data + 5) (k + 1)
  obtain ⟨c₂, h_red⟩ := exists_uniform_residual_bound (L := L)
  refine ⟨max (max c₁ c₂) (infinite_place_coefficient_data + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r t height_of_finite_family_nonneg htA hr h_lin_indep_3 a k₁ h_good_regime
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol (infinite_place_coefficient_data + k + 10) := hE.mono (le_max_right _ _)
  have hcR : infinite_place_coefficient_data + k + 10 ≤ E.nat_matrix_to_real := w_unipotent.1
  have hZT : E.Z ^ (infinite_place_coefficient_data + k + 10) ≤ E.sc.T := w_unipotent.2.1
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have jac_det_field : 1 ≤ E.Z := by linarith
  have analytic_approx : 1 ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < E.sc.T := by linarith
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have he0 : 0 < E.sc.e := E.sc.chain_edge_lengths_positive
  have g_nonzero_tau : 0 < E.sc.τ := E.sc.tau_positive_2
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have h_z_pow_bound_4 : ∀ j, j ≤ infinite_place_coefficient_data + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ jac_det_field hj).trans hZT
  have h_le_to_nat : E.Z ≤ E.sc.T := by simpa using h_z_pow_bound_4 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.beta_T_bounds.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_z_nonneg.le h_le_to_nat _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have h_norm_le_eps : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ analytic_approx)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have h_delta_bound_3 : 0 ≤ ρ := by positivity
  have h_z_pow_eq_rho : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have fiber_count_bound : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← h_z_pow_eq_rho]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have rho_sigma_bound : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; linarith
    have := inv_nonneg.2 (pow_nonneg h_z_nonneg.le k)
    nlinarith
  have h_analytic_data : uniform_random_variable (fun o k => X k o) := indep_fst hF.2.2.1
  have four_k_eq : uniform_random_variable (X k₁) := (indep_pi_iff.1 h_analytic_data).1 k₁
  set y := E.ℛ.sieve_map_definition a q (X k₁) with h_y_def_2
  have hy0 : y.step_mean = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, h_good_regime.1, h_good_regime.2.1, h_good_regime.2.2.2.1, h_good_regime.2.2.2.1,
      h_good_regime.2.2.2.2, four_k_eq, rfl⟩).1.1
  have h_y_pow_ne_zero : norm_from_origin y ≤ E.Z := by
    have h := h_red E h_prob_indep_bound_5 m q a (X k₁) h_good_regime four_k_eq
    have := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 y
    nlinarith
  have h_main_2 := spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_families.energy_form_bound E h_good_regime
  obtain ⟨hU, hpr, hG, h_loc_all, log_e_eq_bx, log_measure_bound⟩ :=
    spectral_character_approximation.evaluation_map_split.decompose_zmod_fin E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF r hr h_lin_indep_3 k₁
  set poly_map := spectral_character_approximation.evaluation_map_split.crt_project_to_divisor E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁ with crt_project
  set V := spectral_character_approximation.evaluation_map_split.split_high_low E block_diagonal_matrix_house_bound_infrastructure r X full_theorem_hypotheses_bundle k₁ with h_eval_2
  obtain ⟨h_bound_100, hUV, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨h_indep_gaussian, inner_product_bound⟩ := indep_pair_map_add_and_orthogonal (W := E.w.W) h_ae_linear
  have h_indep_pairing := (spectral_character_approximation.dense_embedding_data.independent_pairing_decomposition E.S hU).2
  set G := E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure (E.P ^ r) X full_theorem_hypotheses_bundle with h_zero_2
  have h_group_eq : G = kernel_quotient_path_construction E.w.W poly_map ⊞₂ kernel_quotient_path_construction E.w.W V := hG.symm.trans h_indep_gaussian
  have step_mean_zero_4 : (kernel_quotient_path_construction E.w.W poly_map).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid h_bound_100.1)).1
  have h_step_mean_zero : (kernel_quotient_path_construction E.w.W V).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid hUV.1)).1
  have measurable_g : G.step_mean = 0 := by rw [← hG]; exact (E.w.W.F_d_vanishes (kernel_quotient_valid hU.1)).1
  have h_first : (kernel_quotient_path_construction E.w.W (E.lift_to_power r (X k₁))).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid h_loc_all)).1
  have log_e_nonneg : 0 ≤ Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have h_log_nonneg_65 : 0 ≤ Real.log (Fintype.card ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → vec_mod_q E.w.D q) × ({b : ι // b ≠ block_diagonal_matrix_house_bound_infrastructure k₁} → vec_mod_q E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (infinite_place_coefficient_data + 4) := pow_le_pow_right₀ jac_det_field (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (infinite_place_coefficient_data + 4) ≤ E.Z ^ (infinite_place_coefficient_data + 6) := by
      rw [show infinite_place_coefficient_data + 6 = (infinite_place_coefficient_data + 4) + 2 by omega, pow_add E.Z (infinite_place_coefficient_data + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos h_z_nonneg (infinite_place_coefficient_data + 4)).le
      linarith
    linarith [h_z_pow_bound_4 (infinite_place_coefficient_data + 6) (by omega)]
  have h_indep_family_2 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have special_repr_impl : H V ≤ E.sc.T ^ 2 := by rw [uniform_random_variable.H hUV]; linarith
  have hHp : H (shifted_pair poly_map V) ≤ E.sc.T ^ 2 := by
    rw [uniform_random_variable.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have h_log_card_bound : Real.log (Fintype.card (vec_mod_q E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have prime_lift : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form y (kernel_quotient_path_construction E.w.W V) :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.lower_bound_y_x_z E.ℛ hc1 h_main_2 h_good_regime.2.2.2.2 four_k_eq hUV.1 special_repr_impl
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form y G := by
    rw [← hG]; exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.lower_bound_y_x_z E.ℛ hc1 h_main_2 h_good_regime.2.2.2.2 four_k_eq hU.1 hHp
  set eta_T_extended : ℝ≥0 := t.toNNReal with applied_result
  have h_eta_eq_t : (eta_T_extended : ℝ) = t := Real.coe_toNNReal t height_of_finite_family_nonneg
  have h_a_2 : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold main_structure_spectral_character_approximation.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have gamma_inv_in_a : t ≤ E.g.β * E.Z := by rw [← h_a_2]; exact htA
  have h_step_mean_zero_22 : (eta_T_extended • G).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, measurable_g, mul_zero]
  have number_field_height_bound_main : inner_product_form y.is_rat_of (eta_T_extended • G).is_rat_of ≤ E.S.b y (E.S.base_point (eta_T_extended • G)) :=
    (entropy_decomposition_determinant.theory_with_continuous_lub.inner_product_and_distance_inequality E.S.pair_equiv_fin_mul y (eta_T_extended • G)).1
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve hy0, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_22, normed_smul_metric_space.inner_smul_right_normed_cone_structure, h_eta_eq_t] at number_field_height_bound_main
  have ideal_restriction_norm_bound : -(E.g.β * ρ) ≤ t * inner_product_form y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * inner_product_form y G := by
      have := mul_le_mul_of_nonneg_left hPG height_of_finite_family_nonneg
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul gamma_inv_in_a hε (by positivity) (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left fiber_count_bound beta_ne_zero.le
    linarith
  have h_sigma_beta : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) beta_ne_zero.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (kernel_quotient_path_construction E.w.W (E.lift_to_power r (X k₁))) (kernel_quotient_path_construction E.w.W poly_map) ≤ 4 * E.sc.e :=
    (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sieve_transfer_coboundary_bounds.closeness_of_nearby_sieve_configurations E.w E.sc h_loc_all h_bound_100.1 hpr (by nlinarith) h_log_card_bound).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 analytic_approx))
  have hm1 : (eta_T_extended • kernel_quotient_path_construction E.w.W (E.lift_to_power r (X k₁))).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_first, mul_zero]
  have exponential_inverse_for_level_two : (eta_T_extended • kernel_quotient_path_construction E.w.W poly_map).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_mean_zero_4, mul_zero]
  have hbF := additive_combinatorics_sieve.b_joint_lipschitz E.S.pair_equiv_fin_mul hy0 hy0 hm1 exponential_inverse_for_level_two
  rw [dist_self, zero_mul, add_zero, normed_smul_metric_space.dist_smul_nnreal, h_eta_eq_t] at hbF
  have spectrum_map_composition_2 : norm_from_origin y * (t * dist (kernel_quotient_path_construction E.w.W (E.lift_to_power r (X k₁))) (kernel_quotient_path_construction E.w.W poly_map)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul h_y_pow_ne_zero (mul_le_mul gamma_inv_in_a hdist dist_nonneg (by positivity)) (by positivity) h_z_nonneg.le
  have zmod_two_2 : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← h_z_pow_eq_rho, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ beta_ne_zero.le
    exact mul_le_mul_of_nonneg_left h_norm_le_eps (by positivity)
  have h_num_ne_zero : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, h_a_2]; positivity
  set t' : ℝ≥0 := eta_T_extended / E.A with h_t_def_3
  have h_eta_eq_2 : E.A * t' = eta_T_extended := mul_div_cancel₀ eta_T_extended h_num_ne_zero.ne'
  have h_t_exists_2 : t' ≤ 1 := by
    rw [h_t_def_3, div_le_one h_num_ne_zero, applied_result]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ x : E.w.W.M.F, E.A • (t' • x) = eta_T_extended • x := fun x => by rw [smul_smul, h_eta_eq_2]
  have h_extra_11 : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, h_eta_eq_2, h_eta_eq_t]
  have hu0 : (t' • kernel_quotient_path_construction E.w.W poly_map).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_mean_zero_4, mul_zero]
  have hw0 : (t' • kernel_quotient_path_construction E.w.W V).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h_step_mean_zero, mul_zero]
  have h_le_self_pow_2 : E.Z ≤ E.Z ^ (infinite_place_coefficient_data + 5) := le_self_pow₀ jac_det_field (by omega)
  have n_le_e : norm_from_origin (kernel_quotient_path_construction E.w.W poly_map) ≤ E.Z ^ (infinite_place_coefficient_data + 5) := by
    have h := residual_squared_equals_log_card E poly_map h_bound_100
    have h2 : norm_from_origin (kernel_quotient_path_construction E.w.W poly_map) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [log_e_eq_bx]
    have h3 := (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ jac_det_field (by omega))
  have h_support_subset_5 : norm_from_origin (kernel_quotient_path_construction E.w.W V) ≤ E.Z ^ (infinite_place_coefficient_data + 5) := by
    have h := residual_squared_equals_log_card E V hUV
    have a1 : 2 * E.Z ^ (infinite_place_coefficient_data + 4) ≤ (E.Z ^ (infinite_place_coefficient_data + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (infinite_place_coefficient_data + 4) ≤ E.Z * E.Z ^ (infinite_place_coefficient_data + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (infinite_place_coefficient_data + 5) := by ring
        _ ≤ E.Z ^ ((infinite_place_coefficient_data + 5) * 2) := pow_le_pow_right₀ jac_det_field (by omega)
    have h2 : norm_from_origin (kernel_quotient_path_construction E.w.W V) ^ 2 ≤ (E.Z ^ (infinite_place_coefficient_data + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h2
  have h_product_bound_7 : norm_from_origin (t' • kernel_quotient_path_construction E.w.W poly_map) ≤ E.Z ^ (infinite_place_coefficient_data + 5) := by
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact (mul_le_of_le_one_left (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_t_exists_2).trans n_le_e
  have hwn : norm_from_origin (t' • kernel_quotient_path_construction E.w.W V) ≤ E.Z ^ (infinite_place_coefficient_data + 5) := by
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact (mul_le_of_le_one_left (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) h_t_exists_2).trans h_support_subset_5
  have h_main_bound_3 : inner_product_form (E.S.residual_map (t' • kernel_quotient_path_construction E.w.W poly_map)) (E.S.residual_map (t' • kernel_quotient_path_construction E.w.W V)) -
      inner_product_form (t' • kernel_quotient_path_construction E.w.W poly_map) (t' • kernel_quotient_path_construction E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.residual_map (t' • kernel_quotient_path_construction E.w.W poly_map) = t' • E.S.field_access poly_map := additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul _ _ _
    have e2 : E.S.residual_map (t' • kernel_quotient_path_construction E.w.W V) = t' • E.S.field_access V := additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul _ _ _
    rw [e1, e2, normed_smul_metric_space.smul_invariant_dist, normed_smul_metric_space.smul_invariant_dist, h_indep_pairing, inner_product_bound]
    simp only [mul_zero, sub_self]
    positivity
  have hR := ball_bounded_prop E h_approx_condition y (t' • kernel_quotient_path_construction E.w.W poly_map) (t' • kernel_quotient_path_construction E.w.W V) hy0 hu0 hw0 (h_y_pow_ne_zero.trans h_le_self_pow_2) h_product_bound_7 hwn h_main_bound_3
  rw [← normed_smul_metric_space.smul_dist_add, aeval_homogeneous_scaling_span_integrality_transcendence, aeval_homogeneous_scaling_span_integrality_transcendence, ← h_group_eq, normed_smul_metric_space.inner_smul_right_normed_cone_structure, ← mul_assoc, h_extra_11] at hR
  have h_inner_bound_2 : -(E.g.β * ρ) ≤ t * inner_product_form y (kernel_quotient_path_construction E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * inner_product_form y (kernel_quotient_path_construction E.w.W V) := by
      have := mul_le_mul_of_nonneg_left prime_lift height_of_finite_family_nonneg
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul gamma_inv_in_a hε (by positivity) (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left fiber_count_bound beta_ne_zero.le
    linarith
  have reduction_coordinate_height_dichotomy : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left rho_sigma_bound beta_ne_zero.le
    linarith
  have h_root_erase := (abs_sub_le_iff.1 hbF).1
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
