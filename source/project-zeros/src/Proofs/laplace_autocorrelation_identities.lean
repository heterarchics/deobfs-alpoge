module

public import Proofs.prime_sum_integral
public import Proofs.sieve_density_frobenius
public import Proofs.correction_function_spectral
public import Proofs.dirichlet_sum_formula
public import Proofs.laplace_fourier_inversion
public import Proofs.integral_shift_identity

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace laplace_autocorrelation_identities

open fourier_analysis

theorem integral_commutes_with_conjugate (T : ℝ) (f : ℝ → ℂ) :
    (∫ u in (0 : ℝ)..T, starRingEnd ℂ (f u)) = starRingEnd ℂ (∫ u in (0 : ℝ)..T, f u) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem at_imaginary (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    laplace_transform_fourier_analysis T F (t * I) = complex_exponential_integral T F t := by
  unfold laplace_transform_fourier_analysis complex_exponential_integral
  congr 1
  funext u
  ring_nf

theorem at_neg_imaginary (T : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    laplace_transform_fourier_analysis T F (-(t * I)) = starRingEnd ℂ (complex_exponential_integral T F t) := by
  unfold laplace_transform_fourier_analysis complex_exponential_integral
  rw [← integral_commutes_with_conjugate]
  congr 1
  funext u
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem sum_product_formula (T : ℝ) (F : G → ℝ → ℝ) (z : ℂ) :
    ∑ σ : G, complex_group_autocorrelation T F σ z =
      (∑ τ : G, laplace_transform_fourier_analysis T (F τ) z) * ∑ τ : G, laplace_transform_fourier_analysis T (F τ) (-z) := by
  unfold complex_group_autocorrelation
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem sum_squared_norm (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, complex_group_autocorrelation T F σ (t * I) = ((‖∑ τ : G, complex_exponential_integral T (F τ) t‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_product_formula]
  simp only [at_imaginary, at_neg_imaginary, ← map_sum, Complex.mul_conj']
  push_cast
  ring

theorem weighted_sum_identity_laplace_autocorrelation_identities (D : analytic_input_data sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    ∑ σ : G, D.coef σ k * complex_group_autocorrelation T F σ (t * I) = D.dirichlet_cross_term T k F F t := by
  simp only [complex_group_autocorrelation, analytic_input_data.dirichlet_cross_term, at_imaginary, at_neg_imaginary]

theorem imaginary_part_zero_laplace_autocorrelation_identities (D : analytic_input_data sh) (T : ℝ) (k : D.idx) (F : G → ℝ → ℝ) (t : ℝ) :
    (D.dirichlet_cross_term T k F F t).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [analytic_input_data.dirichlet_cross_term, map_sum, map_mul, Complex.conj_conj, ← D.coef_star_symm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun σ => ?_
  simp only [Equiv.inv_apply, inv_inv]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  ring

theorem integral_exp_formula_laplace_autocorrelation_identities (T : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    laplace_transform_fourier_analysis T F r = ((∫ u in (0 : ℝ)..T, F u * Real.exp (r * u) : ℝ) : ℂ) := by
  unfold laplace_transform_fourier_analysis
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext u
  push_cast
  ring_nf

theorem dirichlet_series_sum_identity (D : analytic_input_data sh) {T : ℝ} (F : G → ℝ → ℝ) (δ t : ℝ) :
    (∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [logDeriv_apply]
  rw [show (2 + (t : ℂ) * I - 1) = 2 - 1 + t * I by ring, one_div ((Fintype.card G : ℂ) * _),
    mul_inv]
  ring

end laplace_autocorrelation_identities

open fourier_analysis laplace_autocorrelation_identities in
theorem analytic_input_data.main_integral_decomposition (D : analytic_input_data sh) (h_approx_cond_14 : additive_combinatorics_sieve.valid_smoothing_weights sh) {T δ : ℝ} (hT : 0 < T)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : measurable_bounded_variation_support T F) :
    prime_sum_integral_expression sh 0 T δ (exponentially_weighted_function F) =
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
          (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) / Fintype.card G +
        1 / (2 * Real.pi) * (∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, complex_exponential_integral T (F τ) t‖ ^ 2 / Fintype.card G) -
        1 / (2 * Real.pi) * D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ F := by
  have e1 := (has_sum_spectral_series (δ := δ) hT hF sh).unique
    (has_sum_explicit_formula D h_approx_cond_14 hT hF)
  have degree_bound_eq := fun σ => contour_shift_integral_identity hT hF σ (b := 1 / 2 + δ) (c0 := 1 / 2 + δ) (c1 := 2)
    (by linarith) (by norm_num)
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    sub_self, zero_add] at degree_bound_eq
  have hL2 : ∀ σ k, Integrable fun t : ℝ =>
      complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (2 + t * I) := by
    intro σ k
    simpa using integrability_of_kernel_times_log_derivative D hT hδ hδ1 hF σ k (c := 2) (by linarith) le_rfl
  have h_good_structure_bound : ∀ σ k, Integrable fun t : ℝ =>
      complex_group_autocorrelation T F σ (t * I) * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro σ k
    have := integrability_of_kernel_times_log_derivative D hT hδ hδ1 hF σ k (c := 1 / 2 + δ) le_rfl (by linarith)
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      sub_self, zero_add] at this
    exact this
  have h_coeff_vanishes_2 : Integrable fun t : ℝ => ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    refine (integrable_finset_sum Finset.univ fun σ _ =>
      integrable_finset_sum Finset.univ fun k _ => (hL2 σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsplit := fun t => dirichlet_series_sum_identity D (T := T) F δ t
  have e2 : (∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
      (1 / ((Fintype.card G : ℂ) * (2 + t * I - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) (2 + t * I) / D.fn k (2 + t * I)))) =
      (∑ σ : G, ∫ t : ℝ, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) /
          (Fintype.card G : ℂ) -
        ∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (2 + t * I) := by
    simp_rw [hsplit]
    rw [integral_sub ((integrable_finset_sum _ fun σ _ => (degree_bound_eq σ).1).div_const _) h_coeff_vanishes_2,
      integral_div, integral_finset_sum _ fun σ _ => (degree_bound_eq σ).1]
  have eval_rename_sum_inr_eq_aeval_map := integral_shift_identity_fourier_analysis D hT hδ hδ1 hF
  have bounded_rational_projection_from_linear_map : 1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        complex_group_autocorrelation T F σ (2 - (1 / 2 + δ) + t * I) / (2 - 1 + t * I)) -
      1 / (2 * (Real.pi : ℂ)) * (∑ σ : G, ∫ t : ℝ,
        complex_group_autocorrelation T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) =
      ∑ σ : G, complex_group_autocorrelation T F σ (1 - (1 / 2 + δ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => (degree_bound_eq σ).2.2
  have bounded_height_and_index_main_implication : ∑ σ : G, ∫ t : ℝ, complex_group_autocorrelation T F σ (t * I) / (1 / 2 + δ - 1 + t * I) =
      ∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (t * I) / (1 / 2 + δ - 1 + t * I) :=
    (integral_finset_sum _ fun σ _ => (degree_bound_eq σ).2.1).symm
  have hC : (prime_sum_integral_expression sh 0 T δ (exponentially_weighted_function F) : ℂ) =
      (∑ σ : G, complex_group_autocorrelation T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) +
        1 / (2 * (Real.pi : ℂ)) * (∫ t : ℝ,
          (∑ σ : G, complex_group_autocorrelation T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
            (Fintype.card G : ℂ)) -
        1 / (2 * (Real.pi : ℂ)) * ∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (t * I) *
          ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    rw [integral_div, ← bounded_height_and_index_main_implication]
    linear_combination e1 + 1 / (2 * (Real.pi : ℂ)) * e2 - 1 / (2 * (Real.pi : ℂ)) * eval_rename_sum_inr_eq_aeval_map +
      bounded_rational_projection_from_linear_map / (Fintype.card G : ℂ)
  have hres : (∑ σ : G, complex_group_autocorrelation T F σ (1 - (1 / 2 + δ))) / (Fintype.card G : ℂ) =
      (((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) /
          Fintype.card G : ℝ) : ℂ) := by
    rw [sum_product_formula, show (1 : ℂ) - (1 / 2 + δ) = ((1 / 2 - δ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg]
    simp only [integral_exp_formula_laplace_autocorrelation_identities, neg_mul]
    push_cast
    ring
  have h_integrable_5 : Integrable fun t : ℝ =>
      (∑ σ : G, complex_group_autocorrelation T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) / (Fintype.card G : ℂ) :=
    (integrable_finset_sum _ fun σ _ => (degree_bound_eq σ).2.1).div_const _
  have hmid : (∫ t : ℝ,
      (∑ σ : G, complex_group_autocorrelation T F σ (t * I) / (1 / 2 + δ - 1 + t * I)) /
        (Fintype.card G : ℂ)).re =
      ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
        ‖∑ τ : G, complex_exponential_integral T (F τ) t‖ ^ 2 / Fintype.card G := by
    have h := integral_re h_integrable_5
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    rw [← Finset.sum_div, sum_squared_norm,
      show (1 / 2 + (δ : ℂ) - 1 + t * I) = 1 / 2 + δ + t * I - 1 by ring,
      show ((‖∑ τ : G, complex_exponential_integral T (F τ) t‖ ^ 2 : ℝ) : ℂ) / (1 / 2 + δ + t * I - 1) /
          (Fintype.card G : ℂ) =
        ((‖∑ τ : G, complex_exponential_integral T (F τ) t‖ ^ 2 / Fintype.card G : ℝ) : ℂ) *
          (1 / 2 + δ + t * I - 1)⁻¹ by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ t : ℝ, (∑ σ : G, complex_group_autocorrelation T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)) =
      ∑ k, D.dirichlet_cross_term T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro t
    simp only [← weighted_sum_identity_laplace_autocorrelation_identities, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hPL : ∀ k, Integrable fun t : ℝ =>
      D.dirichlet_cross_term T k F F t * logDeriv (D.fn k) (1 / 2 + δ + t * I) := by
    intro k
    refine (integrable_finset_sum Finset.univ fun σ _ => (h_good_structure_bound σ k).const_mul (D.coef σ k)).congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [← weighted_sum_identity_laplace_autocorrelation_identities, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have integral_bound_2 : (∫ t : ℝ, ∑ σ : G, complex_group_autocorrelation T F σ (t * I) *
      ∑ k, D.coef σ k * logDeriv (D.fn k) (1 / 2 + δ + t * I)).re = D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ F := by
    simp_rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    rw [integral_finset_sum _ fun k _ => hPL k, Complex.re_sum]
    unfold analytic_input_data.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := integral_re (hPL k)
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    congr 1
    funext t
    simp only [analytic_input_data.action_2, Complex.mul_re, imaginary_part_zero_laplace_autocorrelation_identities, zero_mul, sub_zero]
    ring
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hC
  rw [hres] at hasFDeriv_re_of_hasDerivAt
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hasFDeriv_re_of_hasDerivAt
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, integral_bound_2, hmid] at hasFDeriv_re_of_hasDerivAt
  exact hasFDeriv_re_of_hasDerivAt

end spectral_character_approximation
