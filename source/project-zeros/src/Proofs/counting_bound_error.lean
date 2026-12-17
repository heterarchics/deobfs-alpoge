module
public import Proofs.modular_gauss_sum_operations
public import Proofs.modular_transform_preservation
public import Proofs.counting_height_bound
public import Proofs.diophantine_approximation_stability
public import Proofs.energy_residual_bounds
public import Proofs.modular_reduction_crt
public import Proofs.lattice_pairing_reduction
public import Proofs.operator_norm_and_concentration
public import Proofs.smoothed_dist_bounds
public import Proofs.sum_preservation_bounds
public import Proofs.isometry_predicate_property
public import Proofs.independent_family_props
public import Proofs.kernel_equivariance_local
public import Proofs.lattice_eval_orthogonal
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

set_option maxHeartbeats 800000 in
theorem main_counting_bound_with_error : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (G : Matrix ι ι ℤ)
      (le_self_pow_one bounded_rat_expr : ι → ℕ) [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (bounded_rat_expr i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)) (H : ι → product_finite_type → vec_mod_q E.w.D (E.complement_power r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (le_self_pow_one i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top) →
      (∀ i, E.P ^ r ∣ le_self_pow_one i) → (∀ i, E.P ^ r ∣ bounded_rat_expr i) → (∀ i, bounded_rat_expr i * E.Υ ≤ le_self_pow_one i) → (∀ i, le_self_pow_one i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one (fun i => modular_subtraction (X i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D))
                          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_matrix_action E G (modular_linear_combination E G r D H) (fun i => modular_subtraction (X i) (D i))))) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one (fun i => modular_subtraction (X i) (D i)) ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (modular_linear_combination E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := main_counting_bound.main_counting_bound_main_counting_bound_2 (L := L) κ
  obtain ⟨c₂, hN⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.exists_multi_dimensional_residual_bound (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G le_self_pow_one bounded_rat_expr _ _ X D H hι hr height_zero_one_bound_2 det_bound_divisibility ha hs hc gauss_theta_witness h_product_bound_6 hDX h_x_is_top hU
  classical
  haveI := E.w.toExt.is_dense_field_ext
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ jac_det_field (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.nat_matrix_to_real := hE.1
  have h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans h_iterate_product_bound_2).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i) := fun i => modular_subtraction (X i) (D i) with hX'
  set D'' : ι → product_finite_type → vec_mod_q E.w.D E.top := modular_linear_combination E G r D H with size_l_bound
  set W : ι → product_finite_type → vec_mod_q E.w.D E.top := modular_matrix_action E G D'' X' with hW
  set is_admissible_algebraic_number : product_finite_type → ∀ i, vec_mod_q E.w.D (le_self_pow_one i) := fun ω i => X' i ω
  set approximation_admissibility : product_finite_type → ∀ i, vec_mod_q E.w.D (bounded_rat_expr i) := fun ω i => D i ω
  set entropy_height_bounds : product_finite_type → ι → vec_mod_q E.w.D (E.complement_power r) := fun ω i => H i ω
  set valuation_and_derivative_properties : product_finite_type → ι → vec_mod_q E.w.D E.top := fun ω i => W i ω
  set doubly_stoch_matrix : product_finite_type → ι → vec_mod_q E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, h_matroid_closure_3⟩ := preservation_of_properties_under_transform E G r X D H h_log_height_le h_product_bound_6 det_bound_divisibility hU
  obtain ⟨hVc, hiv, h_intro_var_19⟩ :=
    hV E (hE.mono (by omega)) r G le_self_pow_one bounded_rat_expr X D H hι hr height_zero_one_bound_2 det_bound_divisibility gauss_theta_witness h_product_bound_6 hDX h_x_is_top hU
  have h_all_in_k0 : uniform_random_variable (shifted_pair is_admissible_algebraic_number (shifted_pair approximation_admissibility entropy_height_bounds)) := hM3
  have b_in_k0 : uniform_random_variable (shifted_pair is_admissible_algebraic_number valuation_and_derivative_properties) := h_matroid_closure_3
  have hUc : uniform_random_variable (shifted_pair doubly_stoch_matrix is_admissible_algebraic_number) := hVc
  have anti_commute : E.family_independence W := hM2
  have h_mem_z : uniform_random_variable is_admissible_algebraic_number := independent_family_measure.indep_fst h_all_in_k0
  have proper_analytic_data_8 : uniform_random_variable (shifted_pair approximation_admissibility entropy_height_bounds) := independent_family_measure.pair_independent_snd h_all_in_k0
  have h_dual_deriv_2 : uniform_random_variable approximation_admissibility := independent_family_measure.indep_fst proper_analytic_data_8
  have proper_analytic_data_18 : uniform_random_variable doubly_stoch_matrix := independent_family_measure.indep_fst hUc
  have proper_analytic_action_28 : ∀ i, uniform_random_variable (X' i) := hM1
  have h_surj_4 : ∀ i, uniform_random_variable (W i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := W)).1 anti_commute).1 i
  have d_is_integral : ∀ i, uniform_random_variable (D i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := D)).1 h_dual_deriv_2).1 i
  have h_proper_analytic_action_11 : ∀ i, uniform_random_variable (D'' i) := fun i => ((entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := D'')).1 proper_analytic_data_18).1 i
  have h_main_2 : ∀ {b : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m b qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  have valuation_ring_prop : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring is_admissible_algebraic_number (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X') :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_main_2 (ha i)) (ha i).2.2.2.2 (proper_analytic_action_28 i)).mono (fun o o' h => congrFun h i)
  have h_galois_action : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair approximation_admissibility entropy_height_bounds) (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (D i) (h_main_2 (hs i)) (hs i).2.2.2.2 (d_is_integral i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have h_contradiction : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D) := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
    E.ℛ.apply_satisfies (D i) (h_main_2 (hs i)) (hs i).2.2.2.2 (d_is_integral i)
  have stabilizer_fixed_pt_11 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring valuation_and_derivative_properties (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W) :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_surj_4 i)).mono (fun o o' h => congrFun h i)
  have hNB : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W) := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
    E.ℛ.apply_satisfies (W i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_surj_4 i)
  have h_unique : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.lift_to_power r (D l) o = E.lift_to_power r (D l) o' := fun l => by
      funext j
      rw [modular_reduction_crt_lift.reduce_mod_cast, modular_reduction_crt_lift.reduce_mod_cast, h1 l]
    show modular_linear_combination E G r D H i o = modular_linear_combination E G r D H i o'
    funext j
    simp only [modular_linear_combination, main_structure_spectral_character_approximation.matrix_transformed_family, hres, h2 i]
  have stabilizer_fixed_pt_21 : entropy_decomposition_determinant.probabilistic_independence_bounds.stabilizer_of_coloring (shifted_pair approximation_admissibility entropy_height_bounds) (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'') :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_proper_analytic_action_11 i)).mono (fun o o' h =>
        h_unique i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have nonpositive_on_special_set : is_nonpositive_on_special_set (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'') :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 E.w _ fun i _ =>
      E.ℛ.apply_satisfies (D'' i) (h_main_2 (hc i)) (hc i).2.2.2.2 (h_proper_analytic_action_11 i)
  have h_is_admissible : entropy_decomposition_determinant.probabilistic_independence_bounds.Loc is_admissible_algebraic_number := h_mem_z.1
  have surj_onto_result : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral h_is_admissible
  obtain ⟨u', hu', ho', g_scaling_exists, exists_g_scaling_functional⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_all_in_k0 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_nonvanishing_3, h_scaling_bound_3, h_scaling_func⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) b_in_k0 (1 : ℝ≥0)
  simp only [one_smul] at ho' g_scaling_exists exists_g_scaling_functional h_nonvanishing_3 h_scaling_func
  have hKA : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) u' (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X' ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D) :=
    ho'.between_add_closed (g_scaling_exists _ valuation_ring_prop) (exists_g_scaling_functional _ h_contradiction h_galois_action)
  have h_extension : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) u' (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) D'') := exists_g_scaling_functional _ nonpositive_on_special_set stabilizer_fixed_pt_21
  have h_param_ineq_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W is_admissible_algebraic_number) u'' (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) W) := h_scaling_func _ hNB stabilizer_fixed_pt_11
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ jac_det_field (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have h_approx_cond_14 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.product_dist_bound_over_index_type E.ℛ (a := c) (X := D'') (X' := W) (Z := is_admissible_algebraic_number) hν (by omega)
    (fun i => h_main_2 (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc h_surj_4
    (by rw [entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.H h_mem_z]; exact h_intro_var_19) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (z l)) hiv
  have analytic_bound := spectral_character_approximation.dense_embedding_data.val_approx_triangle_ineq E.S surj_onto_result hu' hu'' ho' h_nonvanishing_3 hKA h_extension h_param_ineq_2 h_approx_cond_14
  have hnA : norm_from_origin (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a le_self_pow_one X' hι ha proper_analytic_action_28
  have hnS : norm_from_origin (E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) bounded_rat_expr D hι hs d_is_integral
  have hnα : norm_from_origin (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X' ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D) ≤ 2 * E.Z ^ (κ + 1) :=
    (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.subadditivity_of_seminorm _ _).trans (by linarith)
  have he := modular_reduction_crt_lift.energy_bound_inverse_power E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.chain_edge_lengths_positive.le (by positivity)
  have hm : norm_from_origin (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X' ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_z_nonneg k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_z_nonneg.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_z_nonneg.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.lower_bound_z]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [analytic_bound, hm.trans hfin]

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
