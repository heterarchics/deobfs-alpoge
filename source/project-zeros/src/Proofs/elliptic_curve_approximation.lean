module

public import Proofs.diophantine_approximation_stability
public import Proofs.threshold_existence_c_top
public import Proofs.weight_subadditivity
public import Proofs.cardinality_automorphism_bounds
public import Proofs.reduction_distance_bounds
public import Proofs.index_reconstruction_distance
public import Proofs.pairing_lipschitz_bound
public import Proofs.map_distance_parallelogram
public import Proofs.finset_sum_pair_ops

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem elliptic_curve_height_bound_approximation_bounds_and_height_estimates (E : main_structure_spectral_character_approximation L) (K : ℕ) (hE : E.valid_encoding_structure_conditional_midpoint_protocol (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_cd_positive : 0 < E.sc.T := lt_of_lt_of_le one_pos hT
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hcR : K + 2 ≤ E.nat_matrix_to_real := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.nat_matrix_to_real = E.sc.T ^ (E.nat_matrix_to_real - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.nat_matrix_to_real - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos jac_det_field) _) (pow_le_pow_left₀ (by linarith) hZT K)


set_option maxHeartbeats 400000 in
theorem main_approximation_bound_approximation_bounds_and_height_estimates_3 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a s : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → bounded_measurable_function.is_pull_family E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.closeness_condition m r (E.Z ^ k')⁻¹ s → E.good_norm_condition m r E.top →
      ∀ (D D' A : product_finite_type → vec_mod_q E.w.D E.top) (W : product_finite_type → vec_mod_q E.w.D (E.complement_power E.υ)),
        uniform_random_variable D → uniform_random_variable (shifted_pair W D') → uniform_random_variable A → probability_x (fun ω => E.lift_to_power r D ω ≠ E.lift_to_power r D' ω) ≤ E.sc.τ / 8 →
        probability_x (fun ω => E.w.twisted_module_map 1 A ω ≠ E.w.twisted_module_map 1 W ω + 1 * E.w.twisted_module_map 1 D' ω) ≤ E.sc.τ / 8 →
        automorphism_family_distance m a a - (E.Z ^ k)⁻¹ ≤ inner_product_form (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D) (E.eval_S a E.top A) := by
  intro k
  obtain ⟨cF, hF⟩ := existence_of_threshold_c_top (L := L)
  obtain ⟨c1, h1⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_of_sum_by_average (L := L) 1 (k + 3)
  obtain ⟨cN, hN⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.single_var_weight_sq_bound (L := L)
  obtain ⟨cG, hG⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.exists_cubic_bound_on_automorphism_distance (L := L)
  refine ⟨k + 3, cF + c1 + cN + cG + k + 5, ?_⟩
  intro E hE m r a s hm1 witt_map_eq hmn h_hypothesis h_intro_61 hr hle chi_exists depth_bound_hypothesis D D' A W hD h_intro_19 hA hres h_approx_cond_14
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have h_div : 0 < E.Z := by linarith
  have h_one_le_entry : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have house_degree_ge_two : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_ramification_tower : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := elliptic_curve_height_bound_approximation_bounds_and_height_estimates E (k + 3) (hE.mono (by omega))
  obtain ⟨h_18, h_a_le_d⟩ := hF E (hE.mono (by omega)) m r a hm1 witt_map_eq hmn h_hypothesis hr depth_bound_hypothesis
  obtain ⟨h_mul_le_26, h_pow_2⟩ := hF E (hE.mono (by omega)) m r s hm1 witt_map_eq hmn h_intro_61 hr depth_bound_hypothesis
  have htA : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_hypothesis⟩
  have htS : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m s := ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_intro_61⟩
  have h_good_seq : is_admissible_packing E.w E.sc m E.top := h_18.2.2.2.2
  have h_good_seq_properties : is_admissible_packing E.w E.sc m (E.complement_power E.υ) := h_a_le_d.2.2.2.2
  have hD' : uniform_random_variable D' := h_intro_19.snd
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ jac_det_field)
  have h_eps_bound_7 : (E.Z ^ k)⁻¹ = ε * E.Z ^ 3 := by
    rw [hε, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have s1 : dist (E.eval_S s E.top D) (E.eval_S s E.top D') ≤ ε := chi_exists E.top E.top D D' depth_bound_hypothesis depth_bound_hypothesis hD hD' hres
  let option_option_indexed_nat : Bool → ℕ := fun b => cond b E.top (E.complement_power E.υ)
  have hq : ∀ b, NeZero (option_option_indexed_nat b) := fun b => by
    cases b
    · exact E.complement_power_ne_zero _
    · exact E.top_ne_zero_x
  let option_option_family_morphism : ∀ b, product_finite_type → vec_mod_q E.w.D (option_option_indexed_nat b) := fun b => Bool.rec (motive := fun b => product_finite_type → vec_mod_q E.w.D (option_option_indexed_nat b)) W D' b
  let option_option_indexed_element : Bool → bounded_measurable_function L := fun b => cond b s a
  have h_good_regime : ∀ b, E.parameter_size_constraints_complexity_degree_bounds m (option_option_indexed_element b) (option_option_indexed_nat b) := fun b => by
    cases b
    · exact h_a_le_d
    · exact h_mul_le_26
  have left_kernel_of_one_minus_eps : E.family_independence option_option_family_morphism := by
    let e : (vec_mod_q E.w.D (E.complement_power E.υ) × vec_mod_q E.w.D E.top) ≃ (∀ b, vec_mod_q E.w.D (option_option_indexed_nat b)) :=
      { toFun := fun p b => Bool.rec (motive := fun b => vec_mod_q E.w.D (option_option_indexed_nat b)) p.1 p.2 b
        invFun := fun f => (f false, f true)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl }
    have := independent_family_measure.indep_equiv_map h_intro_19 e
    unfold main_structure_spectral_character_approximation.family_independence
    convert this using 1
    funext o b
    cases b <;> rfl
  have hcard : (Fintype.card Bool : ℝ) ≤ E.Z ^ 1 := by simp; linarith
  have s2 := h1 E (hE.mono (by omega)) m option_option_indexed_element option_option_indexed_nat option_option_family_morphism hcard h_good_regime left_kernel_of_one_minus_eps
  have metric_space_property : ∀ {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : Bool → X),
      span_of_finset_pairwise Finset.univ u = u false ⊞₂ u true := by
    intro X _ _ _ u
    rw [Fintype.univ_bool, entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.finset_sum_pair (by decide) u, entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity]
  rw [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, metric_space_property, metric_space_property] at s2
  change dist (E.S.residual_map (E.ℛ.sieve_map_definition a (E.complement_power E.υ) W ⊞₂ E.ℛ.sieve_map_definition s E.top D'))
    (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D') ≤ ε at s2
  have main_theorem_chain_2_main_implication_chains := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_two_constructions E.ℛ h_one_le_entry htA htS hle h_good_seq_properties h_good_seq h_good_seq h_intro_19 hA 1 (Or.inl rfl) h_approx_cond_14
  have sqrt_nonneg_limit := (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans main_theorem_chain_2_main_implication_chains
  set u := E.ℛ.sieve_map_definition a E.top A with hu
  set v := E.ℛ.sieve_map_definition s E.top D' with boolean_component_weight
  set x := E.ℛ.sieve_map_definition a (E.complement_power E.υ) W with hx
  set kernel_vanishes_on_range_complement := E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D with hV0
  set Y := E.S.residual_map (u ⊞₂ v) with hY
  set U := E.eval_S a E.top A with hU
  have d1 : dist kernel_vanishes_on_range_complement (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D') ≤ ε := by
    have := entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz (E.eval_S a (E.complement_power E.υ) W) (E.eval_S s E.top D) (E.eval_S a (E.complement_power E.υ) W)
      (E.eval_S s E.top D')
    rw [dist_self, zero_add] at this
    exact this.trans s1
  have d2 : dist (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D') (E.S.residual_map (x ⊞₂ v)) ≤ ε := by
    rw [dist_comm]; exact s2
  have d3 : dist (E.S.residual_map (x ⊞₂ v)) Y ≤ ε := by
    rw [dist_comm]; exact sqrt_nonneg_limit.trans h_ramification_tower
  have formal_derivative_lift : dist kernel_vanishes_on_range_complement Y ≤ 3 * ε := by
    have t1 := dist_triangle kernel_vanishes_on_range_complement (E.eval_S a (E.complement_power E.υ) W ⊞₂ E.eval_S s E.top D') (E.S.residual_map (x ⊞₂ v))
    have t2 := dist_triangle kernel_vanishes_on_range_complement (E.S.residual_map (x ⊞₂ v)) Y
    linarith
  have g1 : norm_from_origin u ^ 2 + inner_product_form u v ≤ inner_product_form Y U := parallelogram_inequality_approximation_bounds_and_height_estimates E.S u v
  have g2 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ h_one_le_entry house_degree_ge_two htA htA h_good_seq hA
  rw [entropy_decomposition_determinant.normed_smul_metric_space.norm_sq_eq_sq_norm] at g2
  have eta2_over_eta3_cubed := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ h_one_le_entry htA htS h_good_seq h_good_seq hA hD'
  have variable_inl_shifted : automorphism_family_distance m a a - 3 * ε ≤ inner_product_form Y U := by
    have := (abs_le.mp g2).1
    linarith
  have hTi : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) E.sc.sc_T_lower_bound)
  have iterate_height_growth : E.Z ^ 3 + 1 ≤ (E.Z ^ 2) ^ 2 := by nlinarith
  have base_u_squared : norm_from_origin U ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top a A h_18 hA
    have composite_ceil := hG E (hE.mono (by omega)) m a h_hypothesis witt_map_eq
    have h0 : 0 ≤ norm_from_origin U := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have fin_function_fin_equiv_combinatorics : norm_from_origin (E.eval_S s E.top D') ≤ E.Z ^ 2 := by
    have n1 := hN E (hE.mono (by omega)) m E.top s D' h_mul_le_26 hD'
    have composite_ceil := hG E (hE.mono (by omega)) m s h_intro_61 witt_map_eq
    have h0 : 0 ≤ norm_from_origin (E.eval_S s E.top D') := dist_nonneg
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp (by linarith)
  have relative_valuation : norm_from_origin u ≤ E.Z ^ 2 := by rw [← spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S u]; exact base_u_squared
  have norm_le_z_sq : norm_from_origin v ≤ E.Z ^ 2 := by rw [← spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S v]; exact fin_function_fin_equiv_combinatorics
  have param_b_n_k_product : norm_from_origin Y ≤ 2 * E.Z ^ 2 := by
    rw [hY, spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S]
    have := entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz u v 0 0
    rw [entropy_decomposition_determinant.normed_smul_metric_space.midpoint_zero_left] at this
    unfold norm_from_origin at relative_valuation norm_le_z_sq ⊢
    linarith
  have h_triangle_ineq_2 : norm_from_origin kernel_vanishes_on_range_complement ≤ norm_from_origin Y + dist kernel_vanishes_on_range_complement Y := by
    unfold norm_from_origin
    have := dist_triangle kernel_vanishes_on_range_complement Y 0
    linarith
  have Lp := pairing_lipschitz_bound_approximation_bounds_and_height_estimates kernel_vanishes_on_range_complement Y U
  have h_family_bound : norm_from_origin kernel_vanishes_on_range_complement + norm_from_origin Y + norm_from_origin U ≤ 5 * E.Z ^ 2 + 3 * ε := by linarith
  have valuation_bound_submodule_2 : 0 ≤ norm_from_origin kernel_vanishes_on_range_complement + norm_from_origin Y + norm_from_origin U :=
    add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have H_product_rule : dist kernel_vanishes_on_range_complement Y * (norm_from_origin kernel_vanishes_on_range_complement + norm_from_origin Y + norm_from_origin U) ≤ 3 * ε * (5 * E.Z ^ 2 + 3 * ε) :=
    mul_le_mul formal_derivative_lift h_family_bound valuation_bound_submodule_2 (by positivity)
  have hL := (abs_le.mp Lp).1
  have hz : 3 + 15 * E.Z ^ 2 + 9 ≤ E.Z ^ 3 := by nlinarith
  have h_sub_ne_zero : 3 + 15 * E.Z ^ 2 + 9 * ε ≤ E.Z ^ 3 := by linarith
  have key : 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) ≤ ε * E.Z ^ 3 :=
    calc 3 * ε + 3 * ε * (5 * E.Z ^ 2 + 3 * ε) = ε * (3 + 15 * E.Z ^ 2 + 9 * ε) := by ring
      _ ≤ ε * E.Z ^ 3 := mul_le_mul_of_nonneg_left h_sub_ne_zero hε0
  rw [h_eps_bound_7]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates

end
