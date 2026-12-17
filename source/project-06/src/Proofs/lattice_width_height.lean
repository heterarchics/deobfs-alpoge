import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace evaluation_bound_holds

theorem weight_of_sub_unit_le_one (A : masking_structure) (T : A.M.Sub Unit) : poly_resultant (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T).shift_by_neg_mean ≤ 1 := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.top_val
  have h₁ := step_function_structure_entropy_decomposition_determinant.projective_height_bound hm (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T)
  have h₂ : poly_resultant (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule T) ^ 2 ≤ 1 := (step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val T).trans_le ((step_function_structure_entropy_decomposition_determinant.val_le_top T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (norm_nonneg_normed_cone_structure_2 _)).1 h₂)

theorem condition_one_implies_condition_two {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ) {z : ι → K.C → ℤ} (hz : a.good_sequence_properties z) :
    coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end evaluation_bound_holds

open evaluation_bound_holds

theorem prop_implication_chain_n_theorem : implication_chain_n_sieve_bilinear_intersection_axioms := by
  intro prop_chain_e_2 key_implies_structure_holds prop_e_bilinear chain_k A n ι _ _ K dep τ a hK hS V z x hz hx log_height_upper_bound_height_bounds_and_monotonicity
  have f_is_additive := key_implies_structure_holds K hK
  have regular_p_divisibility_factorization := prop_chain_e_2 K.S a.F
  obtain ⟨h_intro_54, total_coeff_degree, h_total_coeff⟩ := chain_k a hK hS V x hx log_height_upper_bound_height_bounds_and_monotonicity
  have approx_condition_d : K.approx_condition_D (((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val)) :=
    (f_is_additive.ind 1 _ 0 h_intro_54 total_coeff_degree hK.rho_ge_one (f_is_additive.mono 0 1 0 f_is_additive.zero zero_le_one)).1
  have alg_hom_result := f_is_additive.mv (a.mv z)⁻¹ _ approx_condition_d.1
  have hmid := alg_hom_result.2.2.2.2 approx_condition_d
  have hinv := ((prop_e_bilinear K).2 dep z 0).2.2.1
  have h_normal_form := ((prop_e_bilinear K).2 dep (-z) 0).2.2.2.1.1
  have uniform_independent_approx : K.S.algebraic_element_condition a.F (((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    regular_p_divisibility_factorization.mono _ _ _ _ _ _ _ (h_total_coeff 1) le_rfl (by linarith [hK.normalized_squared_norm.1])
      (mul_le_mul_of_nonneg_right (hK.q_pow_monotone (by norm_num)) hK.mu_one_nonneg_parameter_bounds_inequalities)
  have h_approx_cond_2 := regular_p_divisibility_factorization.move (lift_z_with_pair K dep z) (lift_z_with_pair K dep (-z)) (a.mv z) _ _ _ _ _ a.indexed_family_indep.1
    (a.twisted_step_bound z (condition_one_implies_condition_two a hz)) h_normal_form hinv uniform_independent_approx
  have htop := a.top _ _ hmid (by positivity) h_approx_cond_2
  have hvol : (A.prime_subgroup a.q).atom_2 (a.mv z • a.Λ) = 0 := (A.degree_scalar_mult a.q (a.mv z) a.Λ).1.trans a.atom_2
  have h₃ := K.S.f_is_additive.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.f_is_additive.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.evaluated_function z (x.eval V.val) =
      -A.dual_weighted_def a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val)) := by
    rw [← h₁]
    simp [main_data_bundle.evaluated_function]
  have hn : poly_resultant ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val)).shift_by_neg_mean ≤ 1 := by
    rw [alg_hom_result.2.1, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure]
    simpa using weight_of_sub_unit_le_one A (x.eval V.val)
  have left_kernel_of_one_minus_eps := hK.j_positive
  have e₁ : K.scaled_lambda 10 * K.J * poly_resultant ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val)).shift_by_neg_mean ≤
      K.scaled_lambda 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.w_pos 10).le left_kernel_of_one_minus_eps.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.scaled_lambda 4 * K.J := by
    have := hK.q_pow_pos 15
    have := hK.q_pow_pos 4
    simp only [growth_data_sorting_network_permutation_bounds.scaled_lambda, growth_data_sorting_network_permutation_bounds.lam, Nat.cast_one]
    field_simp
  have e₃ : K.scaled_lambda 10 + K.scaled_lambda 4 + K.scaled_lambda 40 ≤ K.scaled_lambda 2 := by
    linarith [hK.w_antitone (i := 3) (j := 10) (by norm_num), hK.w_antitone (i := 3) (j := 4) (by norm_num),
      hK.w_antitone (i := 3) (j := 40) (by norm_num), hK.w_strict_shrink (i := 2) (j := 3) (by norm_num),
      hK.w_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ left_kernel_of_one_minus_eps.le
  rw [hΨ]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
