import Proofs.diophantine_approximation_bounds_2
import Proofs.rule_evaluation_bounds

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E E.ultrafilter_limit_structure_reduction_valuation_roth E.main_result_estimates

theorem double_implication_to_main_goal_proved : threshold_and_existence_imply_bound_property := by
  intro scale hL T fin_prod_embedding s m J hyp hl left_kernel_of_one_minus_eps
  obtain ⟨deg_lex_monomial_order⟩ := G.base_case_theorem_holds
  obtain ⟨A⟩ := opaque_nonempty_from_m deg_lex_monomial_order
  obtain ⟨d⟩ := nonempty_of_type_A A
  obtain ⟨-, n0, hQ, h_size_bound_5⟩ := parameter_size_bounds hyp
  have large_exponent_constant : exponent_bound_formula_main_result_estimates T.n * 530 ≠ 0 := by unfold exponent_bound_formula_main_result_estimates; omega
  have box_set : 10 ^ 6 * (threshold_max_approximation_framework 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_size_bound_5
    have h₁ : threshold_max_approximation_framework 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold threshold_max_approximation_framework; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (threshold_max_approximation_framework 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_matrix_eq_2, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [exponential_growth_bound_power_of_two_bounds, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) left_kernel_of_one_minus_eps)
  have hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_matrix_eq_2
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 box_set)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := seq_elem.simple_imp_c trivial_opaque_structure_instance T.n _ _ _ _ J t (diophantine_approximation_bound_from_growth hT hK (log_J_le_t_bound_power_of_two_bounds_2 n0 hT hK depth)) hQ h_size_bound_5 h_matrix_eq_2
  obtain ⟨S, num, sigma_tendsto_at_top, sizes⟩ := hL d (gaussian_moment_pi_bound.divisibility_at_2000 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact via_pre_and_tol ⟨num, sigma_tendsto_at_top, hQ, n0, h_size_bound_5, h_matrix_eq_2, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps)
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow large_exponent_constant _))

end bounded_height_framework.power_of_two_bounds_2
