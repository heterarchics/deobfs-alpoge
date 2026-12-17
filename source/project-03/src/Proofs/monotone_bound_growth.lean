module
public import Proofs.iterated_map_size_bound
public import Proofs.iterate_bound_computability
public import Proofs.bivariate_height_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

private theorem exists_bounded_irreducible_poly.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : exists_bounded_irreducible_poly F K n B) (hB : B ≤ B') : exists_bounded_irreducible_poly F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem geometric_setup_linear_recurrence_and_polynomial_bounds.bounded_generation_structure.bound_from_iterated_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (quadratic_in_m_t g d) → X.K} (he : X.bounded_generation_structure J e) :
    exists_bounded_irreducible_poly X.F X.K (8 * g - 8) ((iterated_99_composition^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.existence_of_two_polynomials_with_bounded_height (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have z_sub_x_ne_zero : 8 ≤ G^[2] b := hG.iterate_bound_1000 (i := 0) (by norm_num)
  have h_entropy_bound_2 : 8 * g ≤ G^[3] b := hG.dual_scalar_mul_le z_sub_x_ne_zero (hG.weight_dominate 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings h_entropy_bound_2
  have h4 : 4 ≤ G^[3] b := hG.iterate_bound_1000 (i := 1) (by norm_num)
  have h_n_ge_four : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.two_pow_q_le_C hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.dual_scalar_mul_le (hG.up z_sub_x_ne_zero (by omega)) h_n_ge_four
  have fourier_parity := geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg (hG.weight_dominate 5 hgb) (hG.weight_dominate 5 hd) hc he hE
  have co_intertwining : ∀ i j, diophantine_approximation_height_bounds.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    size_from_height_scaled_le_iff.1 ((make_size_from_height_scaled X.F J).coeff_bound_via_house hG ((make_size_from_height_scaled X.F J).poly_height_instance.coeff_bound_via_house hG fourier_parity j) i)
  have pm_intertwining := height_bound_for_bivariate_root hE.poly_c_g_satisfies_condition (hE.good_polynomial_divisibility hg) co_intertwining
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.iterate_succ_strict_growth hn
  have pfaffian_as_determinant_of_submatrix : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.two_pow_q_le_C hs (hG.iterate_bound_1000 (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.dual_scalar_mul_le (hG.up pfaffian_as_determinant_of_submatrix (by omega)) le_rfl
  have left_kernel_of_one_minus_eps : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ iterated_99_composition^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ iterated_99_composition^[1] G b := hG.bounded_iterate_implies_one_step (by norm_num) hN
    exact hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 h1 (by norm_num)
  refine pm_intertwining.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast left_kernel_of_one_minus_eps

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
