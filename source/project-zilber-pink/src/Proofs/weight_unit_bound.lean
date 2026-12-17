import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

private theorem weight_of_sub_unit_le_one (A : matroid_structure_entropy_decomposition_determinant_3) (q : Nat.Primes) (T : A.M.Sub Unit) :
    p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T).is_rat_of ≤ 1 := by
  have hm := (A.pl q).sub_unit_trivial
  have h₁ := step_function_structure_entropy_decomposition_determinant.le_R hm (step_function_structure_entropy_decomposition_determinant.lift_equiv T)
  have h₂ : p_adic_norm_formula (step_function_structure_entropy_decomposition_determinant.lift_equiv T) ^ 2 ≤ 1 := (step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_diameter T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_3 _)).1 h₂)

theorem prop_implication_chain_n_theorem : implication_chain_n_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance key_implies_structure_holds hypothesis_a_2 chain_k
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx log_height_upper_bound_height_bounds_and_monotonicity
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, monotonicity_approximation_property_extension_inverse_action_properties, -⟩ := trivial_opaque_structure_instance.lift_to_QD
  have f_prime_additive := key_implies_structure_holds K hK
  obtain ⟨h_intro_77, total_coeff_degree, h_total_coeff⟩ := chain_k a hK hS V x hx log_height_upper_bound_height_bounds_and_monotonicity
  have approx_condition_d : K.approx_condition_D (((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)) :=
    (f_prime_additive.ind 1 _ 0 h_intro_77 total_coeff_degree hK.rho_ge_one (f_prime_additive.mono 0 1 0 f_prime_additive.zero zero_le_one)).1
  have alg_hom_result := f_prime_additive.mv (a.mv z)⁻¹ _ approx_condition_d.1
  have hmid := alg_hom_result.2.2.2.2 approx_condition_d
  have uniform_independent_approx : ultraproduct_transfer_framework.algebraic_element_condition K.S a.F (((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    monotonicity_approximation_property_extension_inverse_action_properties K.S a.F _ _ _ _ _ _ _ (h_total_coeff 1) le_rfl (by linarith [hK.normalized_squared_norm.1])
      (mul_le_mul_of_nonneg_right (hK.q_pow_monotone (by norm_num)) hK.mu_one_nonneg_parameter_bounds_inequalities)
  have h_approx_cond_3 := hypothesis_a_2 K.S a.F z (a.mv z) _ _ _ _ _ a.indexed_family_indep.1 (a.twisted_step_bound z hz) uniform_independent_approx
  have htop := a.top _ _ hmid (by positivity) h_approx_cond_3
  have hvol : (A.pl a.q).atom_2 (a.mv z • a.Λ) = 0 := (A.degree_scalar_mul_add_log a.q (a.mv z) a.Λ).1.trans a.atom_2
  have h₃ := (trivial_opaque_structure_instance.exact.sum_bounded_by_next_growth A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (trivial_opaque_structure_instance.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.evaluated_function z (x.eval V.val) =
      -dual_weighted_def d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)) := by
    rw [← h₁]
    simp [main_data_bundle.evaluated_function]
  have hn : p_adic_norm_formula ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)).is_rat_of ≤ 1 := by
    rw [alg_hom_result.2.1, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal]
    simpa using weight_of_sub_unit_le_one A a.q (x.eval V.val)
  have left_kernel_of_one_minus_eps := hK.j_positive
  have e₁ : K.scaled_lambda 10 * K.J * p_adic_norm_formula ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)).is_rat_of ≤
      K.scaled_lambda 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.w_pos 10).le left_kernel_of_one_minus_eps.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.scaled_lambda 4 * K.J := by
    have := hK.q_pow_pos 15
    have := hK.q_pow_pos 4
    simp only [growth_data_sorting_network_permutation_bounds.scaled_lambda, growth_data_sorting_network_permutation_bounds.lam, Nat.cast_one]
    field_simp
  have e₃ : K.scaled_lambda 10 + K.scaled_lambda 4 + K.scaled_lambda 40 ≤ K.scaled_lambda 2 := by
    linarith [hK.w_antitone (i := 3) (j := 10) (by norm_num), hK.w_antitone (i := 3) (j := 4) (by norm_num),
      hK.w_antitone (i := 3) (j := 40) (by norm_num), hK.w_strict_shrink (i := 2) (j := 3) (by norm_num), hK.w_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ left_kernel_of_one_minus_eps.le
  rw [hΨ]
  linarith
end bounded_height_framework.E.sieve_parameter_context
