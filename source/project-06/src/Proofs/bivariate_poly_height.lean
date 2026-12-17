import Proofs.number_field_height_descent_2
import Proofs.diophantine_approx_core
import Proofs.integral_point_height_bound
import Proofs.height_bound_nonnegativity
import Proofs.height_house_sum_bounds

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField algebraic_number_theory_minkowski MvPolynomial

theorem multivariate_result_with_coefficients_instance : main_bivariate_statement := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := scaled_integral_point_existence_conclusion K _ G.support fun deg_lex_monomial_order => G.coeff deg_lex_monomial_order
  have h_alg_indep_apply : 0 ≤ H := (D.approximation_condition_weighted_triple_approximation.height_nonneg_height_and_house_sum_bounds _).trans (hH 0)
  have hf : 1 ≤ height_bound_constant_def K := field_lower_bound
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ deg_lex_monomial_order ∈ G.support, diophantine_approximation_height_bounds.ht (G.coeff deg_lex_monomial_order) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun deg_lex_monomial_order _ => hH deg_lex_monomial_order).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast irreducibility_height_bounds.main_bivariate_statement.mv_polynomial_support_card_bound_diophantine_approximation_core G hδ) h_alg_indep_apply
  have co_intertwining : ∀ deg_lex_monomial_order, (∑ n ∈ G.support, monomial n (z n)).coeff deg_lex_monomial_order = if deg_lex_monomial_order ∈ G.support then z deg_lex_monomial_order else 0 := fun deg_lex_monomial_order => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine irreducibility_height_bounds.main_bivariate_statement.index_type_constructor δ K i G Ω x y 1 le_rfl (H + height_bound_constant_def K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun deg_lex_monomial_order => ?_) (fun deg_lex_monomial_order => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, co_intertwining]
    split_ifs with h
    · exact (hz deg_lex_monomial_order h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [co_intertwining, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) h_alg_indep_apply
    split_ifs with h
    · exact (hz deg_lex_monomial_order h).2.trans (by linarith)
    · simp only [map_zero, D.approximation_condition_weighted_triple_approximation.house_zero_height_and_house_sum_bounds, zero_le_one, max_eq_left, Real.log_one]
      linarith

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
