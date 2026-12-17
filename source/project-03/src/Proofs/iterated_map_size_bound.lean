module
public import Proofs.polynomial_height_iteration

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (quadratic_in_m_t g d) → X.K}
  {la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : good_function_structure_probabilistic_independence_bounds G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.bounded_generation_structure J e)
  (hE : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E)
include hG hg hgb hd hc he hE

theorem good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map : (make_size_from_height_scaled X.F J).half_module.size E ≤ G^[i + 30] b := by
  have hP := hE.poly_c_g_satisfies_condition
  have hs0 : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ≠ 0 := hE.ne_zero_of_equiv.1
  have logHeight_nat_bound : E.natDegree = 8 * g - 8 := hE.nat_degree_equals_A_degree hg
  have h_sum_bound_11 : poly_degree_le (8 * g - 8) E := hE.good_polynomial_divisibility hg
  have z_sub_x_ne_zero : 8 * g ≤ G^[i + 3] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans z_sub_x_ne_zero) le_rfl
  have h_fourth_component_3 : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have total_coeff_degree : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, logHeight_nat_bound]
    rw [← total_coeff_degree]
    refine degree_sub_lt_left (by rw [total_coeff_degree, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have hq_remaining : poly_degree_le (8 * g - 8) (E - Y ^ (8 * g - 8)) := h_sum_bound_11.sub_2 (((Y_degree_one (R := X.F)).pow _).mono (by simp))
  have heq : poly_homogeneous_eval (8 * g - 8) (E - Y ^ (8 * g - 8)) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2) =
      (-1 : X.F) • triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [ratio_first_second, ratio_first_third] at h0
    rw [hq_remaining.homogeneous_to_aevalAeval hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have h_linear_map_3 : bounded_height_representations X.F J e 1 (G^[i] b) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2) := by
    have := bounded_height_representations.unit_vector_list (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds] using this
  have house_pow_le_pow_house : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.dual_scalar_mul_le hn (hG.up le_rfl (by omega))
  have house_one_le_one_house_function_and_theta_polynomials : (make_size_from_height_scaled X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (make_size_from_height_scaled X.F J).size_neg_le_iterated_bound hG ((make_size_from_height_scaled X.F J).lam_ge_1 hG)
  have group_convolution_form : bounded_height_representations X.F J e (8 * g - 8) (G^[i + 5] b)
      (poly_homogeneous_eval (8 * g - 8) (E - Y ^ (8 * g - 8)) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2)) := by
    rw [heq]
    exact ((h_linear_map_3.pow _).smul house_one_le_one_house_function_and_theta_polynomials).mono (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl house_pow_le_pow_house)
  have hq : (make_size_from_height_scaled X.F J).half_module.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_from_height (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE h_fourth_component_3 hq_remaining group_convolution_form
  have hY : (make_size_from_height_scaled X.F J).half_module.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (make_size_from_height_scaled X.F J).half_module.two_pow_q_le_C hG ((make_size_from_height_scaled X.F J).poly_height_instance.indeterminate_size_bound hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (make_size_from_height_scaled X.F J).half_module.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
