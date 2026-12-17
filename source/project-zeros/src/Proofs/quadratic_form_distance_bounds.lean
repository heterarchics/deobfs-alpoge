module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem log_bound_from_zmod_solution (hT : sieve_condition sc) (J : w.field_sieve_data sc Q a) :
    weighted_integral_sum_additive_combinatorics_sieve sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.lo_bounded_by_Y⟩
  exact (self_bound_by_log J.iterative_join.1 J.le_one h_r_bound_le_qy hs).trans hT.2.1

theorem t_pow_one_thousandth_ge_one (hT : sieve_condition sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.sc_T_lower_bound]) (by norm_num)

theorem product_e_t_le_one (hT : sieve_condition sc) : 100 * sc.e * sc.T ≤ 1 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have h_ramification_tower : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he valuation_subring_integral.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one valuation_subring_integral]
    exact sc.sc_T_lower_bound
  nlinarith [h_ramification_tower, hinv]

theorem quadratic_form_bound_distance_bounds_composed_maps (hT : sieve_condition sc) (J : w.field_sieve_data sc Q a) {X : product_finite_type → ZMod Q} (hX : uniform_random_variable X) :
    norm_from_origin (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w J hX)).2
  have hg := log_bound_from_zmod_solution hT J
  have h1 := t_pow_one_thousandth_ge_one hT
  have lam_ge_hundred := product_e_t_le_one hT
  linarith

theorem quadratic_form_bound_zeta (hT : sieve_condition sc) (J : w.field_sieve_data sc Q a) {ζ : structure_with_cell_distance_bound w sc q a} (hζ : approximation_structure_zmod_equidistribution_main ζ)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) : norm_from_origin (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.sq_norm_eq_integral_sq X hX)).2
  have hg := log_bound_from_zmod_solution hT J
  have h1 := t_pow_one_thousandth_ge_one hT
  have analytic_approx : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.sc_T_lower_bound])]
    linarith [sc.sc_T_lower_bound]
  linarith

end spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps
