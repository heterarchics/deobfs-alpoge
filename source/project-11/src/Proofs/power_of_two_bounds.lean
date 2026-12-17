import Proofs.approximation_combinatorial_transfer
import Proofs.list_sum_rule_bounds
import Proofs.power_degree_bounds
import Proofs.gaussian_moment_bound

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E E.main_result_estimates

theorem main_construction_result_power_of_two_bounds (scale : threshold_existence_3) (hL : diophantine_approximation_property_power_of_two_bounds) {T : problem_data} {fin_prod_embedding : T.V → ℝ}
    {s : module_map_teichmuller.scale_params} {m Q₀ : ℕ} {J : ℝ} (hyp : local_field_graph_evaluation.wellformedness_conditions T s m) (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k)
    (left_kernel_of_one_minus_eps : exponential_growth_bound_power_of_two_bounds T.n m ≤ J) (prod_monic : (100 * m ^ 3) ^ 12 ≤ Q₀) : prime_existence_property_power_of_two_bounds T fin_prod_embedding s m Q₀ J := by
  obtain ⟨deg_lex_monomial_order⟩ := G.base_case_theorem_holds
  obtain ⟨A⟩ := opaque_nonempty_from_m deg_lex_monomial_order
  obtain ⟨d⟩ := nonempty_of_type_A A
  obtain ⟨-, n0, hQ, h_size_bound_2⟩ := multivariate_polynomial_homogeneous.scale_params.hypothesis_degree_bounds hyp
  have box_set : 10 ^ 6 * (multivariate_polynomial_homogeneous.threshold_M_n 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_size_bound_2
    have h₁ : multivariate_polynomial_homogeneous.threshold_M_n 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold multivariate_polynomial_homogeneous.threshold_M_n; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (multivariate_polynomial_homogeneous.threshold_M_n 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_matrix_eq_3, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [exponential_growth_bound_power_of_two_bounds, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) left_kernel_of_one_minus_eps)
  have hT : 10 ^ 6 * ((multivariate_polynomial_homogeneous.threshold_M_n 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_matrix_eq_3
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 box_set)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := multivariate_polynomial_homogeneous.scale_params.set_cardinality_and_element_bounds (main_inequality_consequence hT hK (log_J_le_t_bound_power_of_two_bounds_3 n0 hT hK depth)) hQ h_size_bound_2 h_matrix_eq_3
  obtain ⟨S, num, lam_ge_100, sizes⟩ := hL d (multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds.divisibility_at_2000 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact main_conclusion_from_precondition ⟨num, lam_ge_100, hQ, n0, h_size_bound_2, h_matrix_eq_3, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps) prod_monic

theorem main_theorem_2 : threshold_and_existence_imply_bound_property := fun scale hL T _ _ m _ hyp hl left_kernel_of_one_minus_eps =>
  have hQ := (multivariate_polynomial_homogeneous.scale_params.hypothesis_degree_bounds hyp).2.2.1
  main_construction_result_power_of_two_bounds scale @hL hyp hl left_kernel_of_one_minus_eps
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold exponent_bound_function_definition; omega) _))

end bounded_height_framework.power_of_two_bounds_2
