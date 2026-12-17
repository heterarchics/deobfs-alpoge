module

public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.counting_bound_independence
public import Proofs.cardinality_automorphism_bounds
public import Proofs.index_restriction_decomposition
public import Proofs.modular_reduction_crt
public import Proofs.lattice_pairing_reduction
public import Proofs.operator_norm_and_concentration
public import Proofs.smoothed_dist_bounds
public import Proofs.sum_preservation_bounds
public import Proofs.isometry_predicate_property
public import Proofs.independence_factorization
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.uniform_random_var_equiv
public import Proofs.kernel_equivariance_local
public import Proofs.lattice_eval_orthogonal
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem transference_entropy_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) ≤ inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (fun i => E.lift_mod_n r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h_intro_14⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.stability_under_perturbation (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := main_counting_bound_2.main_counting_bound_main_counting_bound_3 (L := L) κ
  obtain ⟨c₃, hN⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) κ
  obtain ⟨c₄, h_obtain_5⟩ := crt_combining_and_approximation_framework.existence_of_threshold_c_top (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc chi_exists depth_bound_hypothesis htop hU
  classical
  haveI := E.w.toExt.is_dense_field_ext
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ jac_det_field (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.nat_matrix_to_real := hE.1
  set X' : ∀ i, product_finite_type → vec_mod_q E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, product_finite_type → vec_mod_q E.w.D E.top := fun i => E.lift_mod_n r (D i) (H i) E.top
  set W : ∀ i, product_finite_type → vec_mod_q E.w.D E.top := fun i => E.add_mod_q (D'' i) (X' i)
  set is_admissible_algebraic_number : product_finite_type → ∀ i, vec_mod_q E.w.D (q i) := fun ω i => X' i ω
  set approximation_admissibility : product_finite_type → ι → vec_mod_q E.w.D (E.P ^ r) := fun ω i => D i ω
  set entropy_height_bounds : product_finite_type → ι → vec_mod_q E.w.D (E.complement_power r) := fun ω i => H i ω
  set valuation_and_derivative_properties : product_finite_type → ι → vec_mod_q E.w.D E.top := fun ω i => W i ω
  set doubly_stoch_matrix : product_finite_type → ι → vec_mod_q E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨main_result_instance_witt_vector_weight_filtration, h_decomp_component_4, hVc, hres, hiv, h_intro_var_19, comp_matrix_eq⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr depth_bound_hypothesis htop hU
  have h_all_in_k0 : uniform_random_variable (shifted_pair is_admissible_algebraic_number (shifted_pair approximation_admissibility entropy_height_bounds)) := main_result_instance_witt_vector_weight_filtration
  have b_in_k0 : uniform_random_variable (shifted_pair is_admissible_algebraic_number valuation_and_derivative_properties) := h_decomp_component_4
  have hUc : uniform_random_variable (shifted_pair doubly_stoch_matrix is_admissible_algebraic_number) := hVc
  have hJX : E.family_independence X := independent_family_measure.indep_fst (show uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω) (shifted_pair approximation_admissibility entropy_height_bounds)) from hU)
  have anti_commute : E.family_independence W := independent_family_measure.pair_independent_snd b_in_k0
  have h_mem_z : uniform_random_variable is_admissible_algebraic_number := independent_family_measure.indep_fst h_all_in_k0
  have proper_analytic_data_8 : uniform_random_variable (shifted_pair approximation_admissibility entropy_height_bounds) := independent_family_measure.pair_independent_snd h_all_in_k0
  have h_dual_deriv_2 : uniform_random_variable approximation_admissibility := independent_family_measure.indep_fst proper_analytic_data_8
  have proper_analytic_data_18 : uniform_random_variable doubly_stoch_matrix := independent_family_measure.indep_fst hUc
  have proper_analytic_action_28 : ∀ i, uniform_random_variable (X' i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := X')).1 h_mem_z).1 i
  have h_surj_4 : ∀ i, uniform_random_variable (W i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := W)).1 anti_commute).1 i
  have h_proper_analytic_action_11 : ∀ i, uniform_random_variable (D'' i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := D'')).1 proper_analytic_data_18).1 i
  have param_size_bounds_6 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top := fun i =>
    h_obtain_5 E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have h_aux_height : ∀ _ : ι, E.good_norm_condition m r E.top := fun i => by
    refine approximation_existence_and_bounds.monotone_top E hr ?_
    have h1 := (depth_bound_hypothesis i).1
    have lo_sq_bound : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ lo_sq_bound) (htop i)
    linarith
  have e₁ := h_intro_14 E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc param_size_bounds_6 chi_exists depth_bound_hypothesis h_aux_height hJX anti_commute hres
  have h_main_2 : ∀ {a : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  have valuation_ring_prop : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring is_admissible_algebraic_number (E.product_construction_diophantine_approximation_main_10 b q X') :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_main_2 (hb i)) (hb i).2.2.2.2 (proper_analytic_action_28 i)).mono (fun o o' h => congrFun h i)
  have h_norm_convergence : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 b q X') := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
    E.ℛ.apply_satisfies (X' i) (h_main_2 (hb i)) (hb i).2.2.2.2 (proper_analytic_action_28 i)
  have stabilizer_fixed_pt_11 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring valuation_and_derivative_properties (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_main_2 (param_size_bounds_6 i)) (param_size_bounds_6 i).2.2.2.2 (h_surj_4 i)).mono (fun o o' h => congrFun h i)
  have hNB : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W) := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
    E.ℛ.apply_satisfies (W i) (h_main_2 (param_size_bounds_6 i)) (param_size_bounds_6 i).2.2.2.2 (h_surj_4 i)
  have h_unique : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.lift_mod_n r (D i) (H i) E.top o j = E.lift_mod_n r (D i) (H i) E.top o' j
    simp only [main_structure_spectral_character_approximation.lift_mod_n]
    rw [modular_reduction_crt_lift.reduce_mod_cast E r (D i) o j, modular_reduction_crt_lift.reduce_mod_cast E r (D i) o' j, h1, h2]
  have stabilizer_fixed_pt_21 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair approximation_admissibility entropy_height_bounds) (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'') :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_main_2 (param_size_bounds_6 i)) (param_size_bounds_6 i).2.2.2.2 (h_proper_analytic_action_11 i)).mono (fun o o' h =>
        h_unique i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have nonpositive_on_special_set : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'') :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
      E.ℛ.apply_satisfies (D'' i) (h_main_2 (param_size_bounds_6 i)) (param_size_bounds_6 i).2.2.2.2 (h_proper_analytic_action_11 i)
  have eff_cartier_div : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc approximation_admissibility := h_dual_deriv_2.1
  have h_finite_dim : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair approximation_admissibility entropy_height_bounds) (kernel_quotient_path_construction E.w.W approximation_admissibility) :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.W_Z_satisfies_predicate eff_cartier_div).mono (fun o o' h => congrArg Prod.fst h)
  have nonpos_on_special : is_nonpositive_on_special_set (kernel_quotient_path_construction E.w.W approximation_admissibility) := (additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral (h := E.w.tomasking_structure) eff_cartier_div).apply_satisfies
  have h_is_admissible : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc is_admissible_algebraic_number := h_mem_z.1
  have surj_onto_result : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral h_is_admissible
  obtain ⟨u', hu', ho', g_scaling_exists, exists_g_scaling_functional⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_all_in_k0 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_nonvanishing_3, h_scaling_bound_3, h_scaling_func⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) b_in_k0 (1 : ℝ≥0)
  simp only [one_smul] at ho' g_scaling_exists exists_g_scaling_functional h_nonvanishing_3 h_scaling_func
  have hKA : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) u' (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility) :=
    ho'.between_add_closed (g_scaling_exists _ valuation_ring_prop) (exists_g_scaling_functional _ nonpos_on_special h_finite_dim)
  have h_extension : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) u' (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'') := exists_g_scaling_functional _ nonpositive_on_special_set stabilizer_fixed_pt_21
  have h_param_ineq_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) u'' (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W) := h_scaling_func _ hNB stabilizer_fixed_pt_11
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ jac_det_field (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have h_approx_cond_14 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.product_dist_bound_over_index_type E.ℛ (a := c) (X := D'') (X' := W) (Z := is_admissible_algebraic_number) hν (by omega)
    (fun i => h_main_2 (param_size_bounds_6 i)) (fun i => (param_size_bounds_6 i).2.2.2.2) (fun i => (param_size_bounds_6 i).2.2.2.2) hUc h_surj_4
    (by rw [entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.H h_mem_z]; exact h_intro_var_19) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => lift_vec_to_O (E.w.basis_poly_term 1) (z i)) hiv
  have analytic_bound := spectral_character_approximation.dense_embedding_data.val_approx_triangle_ineq E.S surj_onto_result hu' hu'' ho' h_nonvanishing_3 hKA h_extension h_param_ineq_2 h_approx_cond_14
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep is_admissible_algebraic_number approximation_admissibility :=
    (entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.indep_2 h_all_in_k0).mono (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self _)
      (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_left _ _)
  have h_poly_coeff_nonneg : inner_product_form (E.product_construction_diophantine_approximation_main_10 b q X') (kernel_quotient_path_construction E.w.W approximation_admissibility) = 0 := (indep_conditional_expectation_orthogonality h_ae_linear valuation_ring_prop).2
  have hnA : norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb proper_analytic_action_28
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction E.w.W approximation_admissibility) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [spectral_character_approximation.main_structure_spectral_character_approximation.residual_squared_equals_log_card E approximation_admissibility h_dual_deriv_2]; exact comp_matrix_eq
  have hnα : norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility) ≤ E.Z ^ (κ + 3) := by
    have hsq := norm_sq_expansion (E.product_construction_diophantine_approximation_main_10 b q X') (kernel_quotient_path_construction E.w.W approximation_admissibility)
    rw [h_poly_coeff_nonneg] at hsq
    have h0 : 0 ≤ norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility) := dist_nonneg
    have h_pos_coeff : 0 ≤ norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X') := dist_nonneg
    have hA2 : norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h_pos_coeff hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ jac_det_field (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ jac_det_field (by omega)
    have two_pow_le_ack_three : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.lower_bound_z]
    have hle : norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have alpha_plus_three_le_two_pow_i_two := (abs_le.1 (cross_inner_product_approx (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W)))).2
  rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm] at alpha_plus_three_le_two_pow_i_two
  have hm1 : norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility) *
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := modular_reduction_crt_lift.energy_bound_inverse_power E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.chain_edge_lengths_positive.le (by positivity)
  have exponential_inverse_for_level_two : norm_from_origin (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ h_z_nonneg.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have h_char_eval : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.lower_bound_z])
    have transition_matrix_existence : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_z_nonneg k)
    have h_inv_z_nonneg : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 h_z_nonneg.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 transition_matrix_existence.le
    nlinarith
  have key : inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) ≤
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X' ⊞₂ kernel_quotient_path_construction E.w.W approximation_admissibility)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation

end
