module
public import Proofs.valuation_height_cone
public import Proofs.gauge_function_additivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}

theorem reverse_lipschitz_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : antitone_finitely_supported n y) (hgy : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U)) {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : height_bound_structure_cone_evaluation_bounds_3 S n U Z v y η)
    {w : linear_recurrence_and_polynomial_bounds p W.M} (hw : w.martingale_integrable) {z₀ : W.M.F}
    (hz₀ : inner_product_form z₀ (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z₀) η) :
    inner_product_form η w ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (z₀ ⊞₂ cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) w -
      martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) z₀ w := by
  have hT : all_satisfy_predicate n (scalar_multiple_of_set_sequence y U) := binomial_matrix_interpolation_properties.single_term_is_good hy hU.measurableSet hUI
  have height_of_pair_u_one : norm_from_origin (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) ^ 2 = cone_pairing_sum p n (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence y U) := by
    rw [← cross_eval_same_residue S hT hT one_point_weighted_sum_probabilistic_independence_bounds (some v)]
    show _ = inner_product_form (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v)
    unfold inner_product_form
    rw [dist_self]
    ring
  have hN : norm_from_origin (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) = norm_from_origin η := by
    have e : norm_from_origin (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) ^ 2 = norm_from_origin η ^ 2 := height_of_pair_u_one.trans hη.sq_norm_eq_integral_sq.symm
    have h0 : 0 ≤ norm_from_origin (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) := dist_nonneg
    have k_nonneg : 0 ≤ norm_from_origin η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have height_product_bound_height_invariance_and_dependence : martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) η + inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z₀) η ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (z₀ ⊞₂ cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) η := by
    rw [op_commutativity z₀]
    exact martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := η) (s := option_int_type.def_height_bounds_and_constructions_3 p (some v)) (z := cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have last_component_7 : martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) z₀ η ≤ inner_product_form z₀ (cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) := by
    have := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := η) (s := option_int_type.def_height_bounds_and_constructions_3 p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : norm_from_origin η * norm_from_origin η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) (z₀ ⊞₂ cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) η -
      martingale_type_via_monotone_linear_growth.lipschitz_extension (option_int_type.def_height_bounds_and_constructions_3 p (some v)) z₀ η := by
    have := hη.sq_norm_eq_integral_sq
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) = norm_from_origin η := by rw [dist_op_right, hN]
  have ball_bounded_prop := martingale_type_via_monotone_linear_growth.reverse_lipschitz_bound (ξ := η) (η := w) (s := option_int_type.def_height_bounds_and_constructions_3 p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at ball_bounded_prop
  rcases (dist_nonneg : 0 ≤ norm_from_origin η).lt_or_eq with hpos | house_zero_eq_zero_house_function_and_theta_polynomials
  · exact le_of_mul_le_mul_left ball_bounded_prop hpos
  · have h_cc_nonzero : η = 0 := dist_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials.symm
    have height_of_finite_family_nonneg : cone_with_integer_shift S n (scalar_multiple_of_set_sequence y U) Z v = 0 := dist_eq_zero.1 (hN.trans house_zero_eq_zero_house_function_and_theta_polynomials.symm)
    rw [h_cc_nonzero, height_of_finite_family_nonneg, op_zero_right, sub_self]
    simp [inner_product_form, norm_from_origin, dist_comm]

theorem auxiliary_height_inequality_infinite (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : antitone_finitely_supported n y) (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U)) (hgy : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U)) {η : linear_recurrence_and_polynomial_bounds p W.M}
    (hη : height_bound_structure_cone_evaluation_bounds_3 S n U Z v y η) {w : linear_recurrence_and_polynomial_bounds p W.M} (hw : w.martingale_integrable) {z₀ : W.M.F}
    (hz₀ : inner_product_form z₀ (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z₀) η) :
    inner_product_form η w ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (z₀ ⊞₂ cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) w - martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty z₀ w := by
  have hT : all_satisfy_predicate n (scalar_multiple_of_set_sequence y U) := binomial_matrix_interpolation_properties.single_term_is_good hy hU.measurableSet hUI
  have height_of_pair_u_one : norm_from_origin (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) ^ 2 = cone_pairing_sum p n (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence y U) := by
    rw [← cross_eval_same_residue S hT hT one_point_weighted_sum_probabilistic_independence_bounds none]
    show _ = inner_product_form (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z)
    unfold inner_product_form
    rw [dist_self]
    ring
  have hN : norm_from_origin (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) = norm_from_origin η := by
    have e : norm_from_origin (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) ^ 2 = norm_from_origin η ^ 2 := height_of_pair_u_one.trans hη.sq_norm_eq_integral_sq.symm
    have h0 : 0 ≤ norm_from_origin (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) := dist_nonneg
    have k_nonneg : 0 ≤ norm_from_origin η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have height_product_bound_height_invariance_and_dependence : martingale_type_via_monotone_linear_growth.lipschitz_extension (OnePoint.infty) (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) η + inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ z₀) η ≤
      martingale_type_via_monotone_linear_growth.lipschitz_extension (OnePoint.infty) (z₀ ⊞₂ cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) η := by
    rw [op_commutativity z₀]
    exact martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := η) (s := OnePoint.infty) (z := cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (z' := z₀)
  have hcon := hη.eval_bound_eq hfy y hy hfy hgy
  have support_pair_eq : η.support_pair OnePoint.infty = cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z := by
    have h1 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := η) (s := OnePoint.infty) (z := cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z)
    have h2 := martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (ξ := η) (s := OnePoint.infty)
    have hip : inner_product_form (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (η.support_pair OnePoint.infty) = (norm_from_origin (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) ^ 2 +
        norm_from_origin (η.support_pair OnePoint.infty) ^ 2 - dist (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (η.support_pair OnePoint.infty) ^ 2) / 2 := rfl
    have moller_character_formula : dist (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (η.support_pair OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.sq_norm_eq_integral_sq
      rw [h2] at hip
      nlinarith
    have hd : dist (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (η.support_pair OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm moller_character_formula (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have last_component_7 : martingale_type_via_monotone_linear_growth.lipschitz_extension (OnePoint.infty) z₀ η ≤ inner_product_form z₀ (cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) := by
    have := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [support_pair_eq] at this
  have hΔ : norm_from_origin η * norm_from_origin η ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (OnePoint.infty) (z₀ ⊞₂ cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) η -
      martingale_type_via_monotone_linear_growth.lipschitz_extension (OnePoint.infty) z₀ η := by
    have := hη.sq_norm_eq_integral_sq
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) = norm_from_origin η := by rw [dist_op_right, hN]
  have ball_bounded_prop := martingale_type_via_monotone_linear_growth.reverse_lipschitz_bound (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at ball_bounded_prop
  rcases (dist_nonneg : 0 ≤ norm_from_origin η).lt_or_eq with hpos | house_zero_eq_zero_house_function_and_theta_polynomials
  · exact le_of_mul_le_mul_left ball_bounded_prop hpos
  · have h_cc_nonzero : η = 0 := dist_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials.symm
    have height_of_finite_family_nonneg : cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z = 0 := dist_eq_zero.1 (hN.trans house_zero_eq_zero_house_function_and_theta_polynomials.symm)
    rw [h_cc_nonzero, height_of_finite_family_nonneg, op_zero_right, sub_self]
    simp [inner_product_form, norm_from_origin, dist_comm]

end spectral_character_approximation.cone_evaluation_bounds

