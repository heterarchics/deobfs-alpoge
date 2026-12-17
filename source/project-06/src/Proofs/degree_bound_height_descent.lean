import Proofs.height_growth_factorial
import Proofs.degree_bound_computation
import Proofs.integral_point_height_bound
import Proofs.height_triangle_bounds
import Proofs.common_denominator_height
import Proofs.coefficient_height_bound

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system algebraic_number_theory_minkowski
open bounded_height_framework.D.matrix_proportionality bounded_height_framework.D.approximation_condition_weighted_triple_approximation bounded_height_framework.D.infinite_place_shift_bounds

def homogenized_bivariate_polynomial (a N : ℕ) : ℕ := (hilbert_polynomial_base a N 0 + 1) * (64 * (a + N + 2) ^ 8)

theorem degree_bound_lower_estimates (a N : ℕ) :
    2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ homogenized_bivariate_polynomial a N ∧
      hilbert_polynomial_base a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ homogenized_bivariate_polynomial a N := by
  set s := a + N + 2 with hs
  have pfaffian_as_determinant_of_submatrix : 2 ≤ s := by omega
  have hD : N * (a * (N - 1)) ≤ s ^ 3 := by
    calc N * (a * (N - 1)) ≤ s * (s * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = s ^ 3 := by ring
  have z_sub_x_ne_zero : 8 ≤ s ^ 3 :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ s ^ 3 := Nat.pow_le_pow_left pfaffian_as_determinant_of_submatrix 3
  have hab : (a + 1) * (N + 1) ≤ s ^ 2 :=
    calc (a + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
      _ = s ^ 2 := by ring
  have h_iterate_product_bound_3 : s ^ 3 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_pow_ineq_4 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_degree_triple_prop : s ≤ s ^ 5 := Nat.le_self_pow (by norm_num) s
  have hQ : 2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ 64 * s ^ 8 := by
    have h1 : (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4) ≤ s ^ 2 * (2 * s ^ 3) :=
      Nat.mul_le_mul hab (by omega)
    have h2 : s ^ 2 * (2 * s ^ 3) = 2 * s ^ 5 := by ring
    omega
  have hc : homogenized_bivariate_polynomial a N = (hilbert_polynomial_base a N 0 + 1) * (64 * s ^ 8) := rfl
  rw [hc]
  refine ⟨hQ.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), ?_⟩
  calc hilbert_polynomial_base a N 0 * (2 + N + (a + 1) * (N + 1) * (N * (a * (N - 1)) + 4)) +
        (N * (a * (N - 1)) + 3) ≤ hilbert_polynomial_base a N 0 * (64 * s ^ 8) + 64 * s ^ 8 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hQ) (by omega)
    _ = (hilbert_polynomial_base a N 0 + 1) * (64 * s ^ 8) := by ring

theorem degree_bound_satisfies_descent_step : descent_step_property_algebraic_number_theory_minkowski homogenized_bivariate_polynomial := by
  intro a N F _ _ G α β lam Λ hD hΛ s t hst
  classical
  set X := problem_complexity_measure G α β lam + height_bound_constant_def F with h_ratio_quantity_eq
  set D := N * (a * (N - 1)) with hd_def
  have moller_column_decomposition : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have h_alg_indep_apply := nonneg_algebraic_number_theory_minkowski_7 G α β lam
  have hfe := rank_log_lower_bound (F := F)
  have height_bound_le := field_lower_bound (F := F)
  have hX1 : 1 ≤ X := by linarith
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have log_le_id : 0 ≤ Real.log (Module.finrank ℚ F) := Real.log_natCast_nonneg _
  obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := degree_bound_lower_estimates a N
  set cr := hilbert_polynomial_base a N 0 with h_basis_ext
  set Q := 2 + N + (a + 1) * (N + 1) * (D + 4) with q_zero_eq
  have h_gcd_le_abs_a0 : (Q : ℝ) ≤ homogenized_bivariate_polynomial a N := by exact_mod_cast hc1
  have norm_inv_two_bound : (cr : ℝ) * Q + (D + 3) ≤ homogenized_bivariate_polynomial a N := by exact_mod_cast norm_inv_two_complex_le_one
  have h_cast_nonneg : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h_norm_nonzero : 0 ≤ Λ := by rw [hΛ]; positivity
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_log_two_gt : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases height_of_finite_family_nonneg : t = 0
  · left
    rw [height_of_finite_family_nonneg, height_of_zero_root_height_bounds_3]
    exact h_norm_nonzero
  have h_is_homogeneous_2 := matrix_proportionality.derivative_is_homogeneous hD.form
  have h_ne_zero_right := resultant_nonzero_linear_substitution_homogeneous_polynomials hD
  obtain ⟨j, h_degree_bound_2, q_pow_ne_zero, w_nonzero⟩ := unit_existence_for_update t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (project_x G (derivative G))) (aeval_X_one_nonzero_homogeneous h_is_homogeneous_2 h_ne_zero_right)
  have h_j_le_degree : j ≤ Module.finrank ℚ F + D := h_degree_bound_2.trans (Nat.add_le_add_left (aeval_homogeneous_natDegree_bound_linear_substitution_homogeneous_polynomials h_is_homogeneous_2) _)
  have h_eval_ne_zero_7 : MvPolynomial.eval ![-(j : F), 1] (project_x G (derivative G)) ≠ 0 := by
    rwa [aeval_eval_commutes_linear_substitution_homogeneous_polynomials] at q_pow_ne_zero
  have hℓ := log_j_upper_bound moller_column_decomposition h_j_le_degree
  set ℓ : ℝ := 1 + Real.log (Module.finrank ℚ F) + D with h_lift_sum
  have nonneg_l : 0 ≤ ℓ := by positivity
  have h_l_le_bound : ℓ ≤ (1 + D) * X := by
    have : (D : ℝ) ≤ D * X := le_mul_of_one_le_right hD0 hX1
    linarith
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := w_nonzero (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have j_plus_one_le_t : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ height_of_finite_family_nonneg]; ring
    rw [e]
    exact mul_ne_zero height_of_finite_family_nonneg hu0
  have h_frac_identity : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff height_of_finite_family_nonneg, add_mul, inv_mul_cancel₀ height_of_finite_family_nonneg],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := w_nonzero w
    rw [h_frac_identity, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have h_approx_bound_12 : diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht (t / (1 + (j : F) * t)) + Real.log 2 + Real.log (1 + j) := by
    rw [h_frac_identity, (bounded_height_framework.F.height_basic_properties_hold F (t⁻¹ + (j : F))).2.2.1]
    have h := height_sub_natural_bound (t⁻¹ + (j : F)) j
    rwa [add_sub_cancel_right, (bounded_height_framework.F.height_basic_properties_hold F t).2.2.1] at h
  obtain ⟨m, hm0, hml, h_g_exists, bounded_log_height, alpha_y_coord_eq, h_beta_y_coord_eq⟩ := exists_common_denominator_algebraic_number_theory_minkowski scaled_integral_point_existence_conclusion G α β lam
  have hB0 : 0 ≤ problem_complexity_measure G α β lam + 2 * height_bound_constant_def F := by linarith
  obtain ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_3, h_lift_to_field, h_ring, matrix_step_data, approx_comap_prop, h_param_power_bound, h_log_bound_11, h_bounded_height_3, h_log_house_bound_12⟩ :=
    coefficient_bound_via_lift hD hm0 hB0 nonneg_l hml h_g_exists bounded_log_height alpha_y_coord_eq h_beta_y_coord_eq j hℓ
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = (a + 1) * (N + 1) * (1 + (problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) + ℓ) :=
    ⟨_, rfl⟩
  rw [← matrix_def_proof] at approx_comap_prop h_param_power_bound h_log_bound_11 h_bounded_height_3 h_log_house_bound_12
  have subalgebra_from_hypotheses : M ≤ (a + 1) * (N + 1) * (D + 4) * X := by
    have h1 : 1 + (problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) + ℓ ≤ (D + 4) * X := by linarith
    have h2 : (0 : ℝ) ≤ (a + 1) * (N + 1) := by positivity
    calc M = (a + 1) * (N + 1) * (1 + (problem_complexity_measure G α β lam + 2 * height_bound_constant_def F) + ℓ) := matrix_def_proof
      _ ≤ (a + 1) * (N + 1) * ((D + 4) * X) := mul_le_mul_of_nonneg_left h1 h2
      _ = (a + 1) * (N + 1) * (D + 4) * X := by ring
  have omega1_relation : 0 ≤ M := by rw [matrix_def_proof]; positivity
  have image_bound : ((a + 1) * (N + 1) * (D + 4) : ℝ) * X ≤ Λ := by
    rw [hΛ]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h_gcd_le_abs_a0) h_log_height_nonneg_3
    rw [q_zero_eq]
    push_cast
    linarith
  have m_le_lambda : M ≤ Λ := subalgebra_from_hypotheses.trans image_bound
  have isderm_implies_homogeneity : (m : F) ≠ 0 := by exact_mod_cast hm0
  have delta_ne_zero_4 : project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction)) =
      linear_substitution_alg_hom_linear_substitution_homogeneous_polynomials (m : F) (j : F) (project_x G (derivative G)) := by
    rw [h_lift_to_field]
    exact discriminant_map_commute hD.form.monic _ _
  have height_zero_one_bound : MvPolynomial.eval ![0, 1] (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 := by
    rw [delta_ne_zero_4, eval_of_linear_substitution, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      homogeneous_eval_scaling_homogeneous_poly_house_bounds h_is_homogeneous_2]
    exact mul_ne_zero (pow_ne_zero _ isderm_implies_homogeneity) h_eval_ne_zero_7
  have boolean_component_weight : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have eval_substitution_eq : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (project_x G (derivative G)) := by
    rw [delta_ne_zero_4, eval_of_linear_substitution, boolean_component_weight, homogeneous_eval_scaling_homogeneous_poly_house_bounds h_is_homogeneous_2]
  have existence_special_eigenvector : (lift_to_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [h_lift_to_field, eval_transformed_polynomial_linear_substitution_homogeneous_polynomials hD.form (m : F) (j : F) s t j_plus_one_le_t, hst, mul_zero]
  by_cases hz : MvPolynomial.eval ![1, t] (project_x G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (project_x (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) = 0 := by
      rw [eval_substitution_eq, hz, mul_zero]
    have bounded_integral_power_and_root := height_upper_bound_infinite_place_shift_bounds opaque_theorem_7 rfl h_ring (L := M + N) (by linarith)
      (fun i e => (approx_comap_prop i e).trans (by linarith)) h_param_power_bound height_zero_one_bound hz' hw'
    have sym_index_var : (hilbert_polynomial_base a N (Module.finrank ℚ F) : ℝ) = cr := rfl
    rw [sym_index_var] at bounded_integral_power_and_root
    have hL : 1 + M + N ≤ (Q : ℝ) * X := by
      rw [q_zero_eq]
      push_cast
      have : (N : ℝ) ≤ N * X := le_mul_of_one_le_right valuation_bound_submodule_2 hX1
      linarith
    have h1 : (cr : ℝ) * (1 + (M + N)) ≤ cr * (Q * X) := by
      rw [← add_assoc]
      exact mul_le_mul_of_nonneg_left hL h_cast_nonneg
    have h2 : ((cr : ℝ) * Q + (D + 3)) * X ≤ Λ := by
      rw [hΛ]
      exact mul_le_mul_of_nonneg_right norm_inv_two_bound h_log_height_nonneg_3
    have h3 : 2 + ℓ ≤ (D + 3) * X := by linarith
    linarith
  · right
    refine ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_3, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t),
      { nonneg := h_norm_nonzero, form := h_ring, size := fun i e => (approx_comap_prop i e).trans m_le_lambda, lead := height_zero_one_bound, data := matrix_step_data,
        small := ⟨h_log_bound_11.trans m_le_lambda, h_bounded_height_3.trans m_le_lambda, fun e => (h_log_house_bound_12 e).trans m_le_lambda⟩ }, ?_, existence_special_eigenvector, ?_, hw'⟩
    · rw [eval_substitution_eq]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero isderm_implies_homogeneity j_plus_one_le_t)) hz
    · have cr_nonneg : (0 : ℝ) ≤ cr * Q := by positivity
      have h1 : (D + 3 : ℝ) ≤ homogenized_bivariate_polynomial a      N := by linarith
      have h2 : (D + 3 : ℝ) * X ≤ Λ := by
        rw [hΛ]
        exact mul_le_mul_of_nonneg_right h1  h_log_height_nonneg_3
      have h3 : Real.log 2 + Real.log (1 +   j) ≤ (D + 3) * X := by linarith
      linarith

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
