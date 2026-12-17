import Proofs.viscosity_solution_equiv
import Proofs.cubic_remainder_approximation
import Proofs.squared_norm_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation

open squared_norm_properties

variable {N : ℕ}

private def norm_ratio_first_order_coeff (x v p q : complex_vector_main_multivariable_approximation N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (squared_norm_sum_main_multivariable_approximation x : ℂ) - 2 * (squared_norm_sum_main_multivariable_approximation p : ℂ) * (star x ⬝ᵥ v) / (squared_norm_sum_main_multivariable_approximation x : ℂ) ^ 2

private def norm_ratio_second_order_coeff (x v w p q u : complex_vector_main_multivariable_approximation N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (squared_norm_sum_main_multivariable_approximation x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (squared_norm_sum_main_multivariable_approximation x : ℂ) ^ 2 +
    2 * (squared_norm_sum_main_multivariable_approximation p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (squared_norm_sum_main_multivariable_approximation x : ℂ) ^ 3 - 2 * (squared_norm_sum_main_multivariable_approximation p : ℂ) * (star x ⬝ᵥ w) / (squared_norm_sum_main_multivariable_approximation x : ℂ) ^ 2

private def norm_ratio_remainder_coeff (x v p q : complex_vector_main_multivariable_approximation N) (γ : ℂ) : ℝ :=
  (squared_norm_sum_main_multivariable_approximation (q - γ • x - (star x ⬝ᵥ v / (squared_norm_sum_main_multivariable_approximation x : ℂ)) • p) - normalized_schur_complement x v * squared_norm_sum_main_multivariable_approximation p) / squared_norm_sum_main_multivariable_approximation x

private lemma taylor_expansion_real_part_identity (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have algebraic_integral_closure_valuation_characterization : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_norm_sq_3 : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_norm_sq : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, h_norm_sq_3, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [algebraic_integral_closure_valuation_characterization, h_norm_sq_3, h_norm_sq, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma norm_ratio_taylor_bound (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : complex_vector_main_multivariable_approximation N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ squared_norm_sum_main_multivariable_approximation x → ‖t‖ ≤ s₀ →
      squared_norm_sum_main_multivariable_approximation (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
                                                        squared_norm_sum_main_multivariable_approximation (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        squared_norm_sum_main_multivariable_approximation p / squared_norm_sum_main_multivariable_approximation x + (t * norm_ratio_first_order_coeff x v p q γ).re + (t ^ 2 * norm_ratio_second_order_coeff x v w p q u γ).re +
          ‖t‖ ^ 2 * norm_ratio_remainder_coeff x v p q γ + K * ‖t‖ ^ 3 * (squared_norm_sum_main_multivariable_approximation p + squared_norm_sum_main_multivariable_approximation q + squared_norm_sum_main_multivariable_approximation u + squared_norm_sum_main_multivariable_approximation k + ‖γ‖ ^ 2) := by
  obtain ⟨A, ha_def_2⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [ha_def_2]; positivity
  obtain ⟨K', τ₀, hK', h_tau0_nonneg, log_bound⟩ :=
    cubic_remainder_approximation.rational_function_approximation_cubic_remainder_approximation (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min h_tau0_nonneg one_pos, ?_⟩
  intro x v w r p q u k γ t hx fatou_component hw hr h_deriv_on_ratfunc ht
  have height_eq_one_when_in_ring : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have h_norm_le_tau : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have height_of_finite_family_nonneg : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : squared_norm_sum_main_multivariable_approximation x ≤ A := ha_def_2 ▸ norm_sq_bound_by_norm hx
  have norm_sq_le_bound : squared_norm_sum_main_multivariable_approximation v ≤ A := ha_def_2 ▸ norm_sq_bound_by_norm fatou_component
  have norm_sq_bound_2 : squared_norm_sum_main_multivariable_approximation w ≤ A := ha_def_2 ▸ norm_sq_bound_by_norm hw
  have hnr : squared_norm_sum_main_multivariable_approximation r ≤ A := ha_def_2 ▸ norm_sq_bound_by_norm hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := squared_norm_sum_main_multivariable_approximation p + squared_norm_sum_main_multivariable_approximation q + squared_norm_sum_main_multivariable_approximation u + squared_norm_sum_main_multivariable_approximation k + G with hS
  have h_min_spec : 0 ≤ G := sq_nonneg _
  have hp0 := cone_squared_norm_nonnegativity p
  have zero_character_bounded_denominator := cone_squared_norm_nonnegativity q
  have hu0 := cone_squared_norm_nonnegativity u
  have transition_matrix_existence := cone_squared_norm_nonnegativity k
  have hS0 : 0 ≤ S := by positivity
  have h_ga_le_as : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_poly_coeff_nonneg
  have hγx : squared_norm_sum_main_multivariable_approximation (γ • x) ≤ G * A := by rw [norm_sq_smul_norm_sq_properties_and_scaling]; exact mul_le_mul_of_nonneg_left hnx h_min_spec
  have scaled_norm_sq_le : squared_norm_sum_main_multivariable_approximation (γ • v) ≤ G * A := by rw [norm_sq_smul_norm_sq_properties_and_scaling]; exact mul_le_mul_of_nonneg_left norm_sq_le_bound h_min_spec
  have h_sq_norm_le : squared_norm_sum_main_multivariable_approximation (γ • w) ≤ G * A := by rw [norm_sq_smul_norm_sq_properties_and_scaling]; exact mul_le_mul_of_nonneg_left norm_sq_bound_2 h_min_spec
  have scaled_norm_bound : squared_norm_sum_main_multivariable_approximation ((t * γ) • r) ≤ G * A := by
    rw [norm_sq_smul_norm_sq_properties_and_scaling, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * squared_norm_sum_main_multivariable_approximation r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this h_min_spec) hnr (cone_squared_norm_nonnegativity r) (by positivity)
      _ = G * A := by ring
  have h1 : squared_norm_sum_main_multivariable_approximation (q - γ • x) ≤ 2 * squared_norm_sum_main_multivariable_approximation q + 2 * (G * A) := by linarith [norm_sq_sub_le q (γ • x)]
  have h2 : squared_norm_sum_main_multivariable_approximation (u - γ • v) ≤ 2 * squared_norm_sum_main_multivariable_approximation u + 2 * (G * A) := by linarith [norm_sq_sub_le u (γ • v)]
  have h3 : squared_norm_sum_main_multivariable_approximation (k - γ • w - (t * γ) • r) ≤ 4 * squared_norm_sum_main_multivariable_approximation k + 6 * (G * A) := by
    linarith [norm_sq_sub_le (k - γ • w) ((t * γ) • r), norm_sq_sub_le k (γ • w)]
  have analytic_bound : 0 ≤ A * S := mul_nonneg h_poly_coeff_nonneg hS0
  have norm_sum_bound_2 : squared_norm_sum_main_multivariable_approximation p + squared_norm_sum_main_multivariable_approximation (q - γ • x) + squared_norm_sum_main_multivariable_approximation (u - γ • v) + squared_norm_sum_main_multivariable_approximation (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have h_approx_bound_14 : squared_norm_sum_main_multivariable_approximation p + squared_norm_sum_main_multivariable_approximation (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [cone_squared_norm_nonnegativity (u - γ • v), cone_squared_norm_nonnegativity (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at log_bound
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = squared_norm_sum_main_multivariable_approximation (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (squared_norm_sum_main_multivariable_approximation p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have denominator_bound_bound_expression_positivity := cubic_remainder_approximation.vector_cubic_remainder_bound p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t height_eq_one_when_in_ring
  rw [← hN₃] at denominator_bound_bound_expression_positivity
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = squared_norm_sum_main_multivariable_approximation (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (squared_norm_sum_main_multivariable_approximation x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have scaled_product_param := cubic_remainder_approximation.vector_cubic_remainder_bound x v w r t height_eq_one_when_in_ring
  rw [← hd₃] at scaled_product_param
  have hasFDeriv_re_of_hasDerivAt : ∀ z : ℂ, ∀ a b : complex_vector_main_multivariable_approximation N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (squared_norm_sum_main_multivariable_approximation a + squared_norm_sum_main_multivariable_approximation b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (inner_product_bound_squared_norm_properties a b) (by positivity)
  have h_deriv := hasFDeriv_re_of_hasDerivAt t p (q - γ • x) 1
  have has_deriv_re := hasFDeriv_re_of_hasDerivAt t p (u - γ • v) 2
  have has_deriv_at := hasFDeriv_re_of_hasDerivAt t x v 1
  have h_has_deriv := hasFDeriv_re_of_hasDerivAt t x w 2
  simp only [pow_one] at h_deriv has_deriv_at
  have max_coefficient_norm : 0 ≤ ‖t‖ ^ 3 := by positivity
  have h_norm_sq_nonneg : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := cone_squared_norm_nonnegativity x
  have cons_le_sum_pairs := cone_squared_norm_nonnegativity v
  obtain ⟨log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds, h_log_sum_bound_2⟩ : ∃ log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds : ℝ, log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← h_log_sum_bound_2] at norm_sum_bound_2 h_approx_bound_14 hCS
  have hK1 : 8 * log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds ≤ K₀ * S := by
    have e : K₀ * S = 8 * log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds + 32 * (A * S) + S := by rw [hK₀, h_log_sum_bound_2]; ring
    rw [e]; linarith
  have h_bound_ineq_2 : 2 * log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : squared_norm_sum_main_multivariable_approximation p ≤ K₀ * S := by linarith
  have squared_norm_bound_2 : squared_norm_sum_main_multivariable_approximation p + squared_norm_sum_main_multivariable_approximation (q - γ • x) + squared_norm_sum_main_multivariable_approximation (u - γ • v) ≤ log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds := by
    linarith [cone_squared_norm_nonnegativity (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left h_approx_bound_14 height_of_finite_family_nonneg
  have h_mul_le_mul_5 := mul_le_mul_of_nonneg_left h_bound_ineq_2 height_of_finite_family_nonneg
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left squared_norm_bound_2 h_norm_sq_nonneg
  have h_mul_le_mul_16 := mul_le_mul_of_nonneg_left h_bound_ineq_2 h_norm_sq_nonneg
  have m_ge_three := mul_le_mul_of_nonneg_left norm_sum_bound_2 max_coefficient_norm
  have mul_le_scaled_2 := mul_le_mul_of_nonneg_left hK1 max_coefficient_norm
  have hxv : squared_norm_sum_main_multivariable_approximation x + squared_norm_sum_main_multivariable_approximation v ≤ 2 * A := by linarith
  have moller_column_decomposition := mul_le_mul_of_nonneg_left hxv height_of_finite_family_nonneg
  have h_mul_le_mul_18 := mul_le_mul_of_nonneg_left hK2 height_of_finite_family_nonneg
  have hxw : squared_norm_sum_main_multivariable_approximation v + 2 * (squared_norm_sum_main_multivariable_approximation x + squared_norm_sum_main_multivariable_approximation w) ≤ 5 * A := by linarith
  have modular_difference_expression_derivative := mul_le_mul_of_nonneg_left hxw h_norm_sq_nonneg
  have h_norm_bound_29 : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) h_norm_sq_nonneg
  have h_squared_norm_sum : squared_norm_sum_main_multivariable_approximation x + squared_norm_sum_main_multivariable_approximation v + squared_norm_sum_main_multivariable_approximation w + squared_norm_sum_main_multivariable_approximation r ≤ 4 * A := by linarith
  have h_poly_expr := mul_le_mul_of_nonneg_left h_squared_norm_sum max_coefficient_norm
  have h_coefficient_bound : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) max_coefficient_norm
  obtain ⟨hpos, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := log_bound (squared_norm_sum_main_multivariable_approximation p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (squared_norm_sum_main_multivariable_approximation x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 height_of_finite_family_nonneg h_norm_le_tau h_deriv_on_ratfunc
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine h_deriv.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_norm_sq_nonneg, abs_of_nonneg (cone_squared_norm_nonnegativity _)]
      have := mul_nonneg h_norm_sq_nonneg hp0
      have := mul_nonneg h_norm_sq_nonneg (cone_squared_norm_nonnegativity (q - γ • x))
      linarith)
    (by refine denominator_bound_bound_expression_positivity.trans ?_; linarith)
    (by refine has_deriv_at.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_norm_sq_nonneg, abs_of_nonneg cons_le_sum_pairs]
      linarith)
    (by refine scaled_product_param.trans ?_; linarith)
  have hsum : squared_norm_sum_main_multivariable_approximation p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      squared_norm_sum_main_multivariable_approximation (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have h_sum_eq_13 : squared_norm_sum_main_multivariable_approximation x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      squared_norm_sum_main_multivariable_approximation (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, h_sum_eq_13] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have hx' : 0 < squared_norm_sum_main_multivariable_approximation x := hm.trans_le h_deriv_on_ratfunc
  have h_pos_zero_two : norm_ratio_remainder_coeff x v p q γ = (squared_norm_sum_main_multivariable_approximation (q - γ • x) + ‖star x ⬝ᵥ v / (squared_norm_sum_main_multivariable_approximation x : ℂ)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation p -
      2 * (star x ⬝ᵥ v / (squared_norm_sum_main_multivariable_approximation x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (squared_norm_sum_main_multivariable_approximation x * squared_norm_sum_main_multivariable_approximation v - ‖star x ⬝ᵥ v‖ ^ 2) / squared_norm_sum_main_multivariable_approximation x ^ 2 * squared_norm_sum_main_multivariable_approximation p) / squared_norm_sum_main_multivariable_approximation x := by
    rw [norm_ratio_remainder_coeff, norm_sq_sub_smul_expand]; rfl
  rw [norm_ratio_first_order_coeff, norm_ratio_second_order_coeff, h_pos_zero_two, ← taylor_expansion_real_part_identity t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (squared_norm_sum_main_multivariable_approximation (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      squared_norm_sum_main_multivariable_approximation (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (squared_norm_sum_main_multivariable_approximation p / squared_norm_sum_main_multivariable_approximation x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / squared_norm_sum_main_multivariable_approximation x - squared_norm_sum_main_multivariable_approximation p * (2 * (t * (star x ⬝ᵥ v)).re) / squared_norm_sum_main_multivariable_approximation x ^ 2) +
        ((‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / squared_norm_sum_main_multivariable_approximation x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / squared_norm_sum_main_multivariable_approximation x ^ 2 +
          squared_norm_sum_main_multivariable_approximation p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / squared_norm_sum_main_multivariable_approximation x ^ 3 -
            (‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / squared_norm_sum_main_multivariable_approximation x ^ 2))))
  linarith


private lemma variance_le_norm_sq (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma cone_norm_lower_bound_main_multivariable_approximation {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {B L}
    (h : C.bounded_orthonormal_frame T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have l_pos : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (l_pos i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (l_pos i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have h_meet_step : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ squared_norm_sum_main_multivariable_approximation (X z) := norm_squared_upper_bound_norm_integral_bounds_2 _

private lemma norm_continuous_at_composition {f : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => squared_norm_sum_main_multivariable_approximation (f x)) z :=
  squared_norm_continuous_on_complex_vectors.continuousAt.comp hf

private lemma inner_product_continuous_at_main_multivariable_approximation {f g : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma analytic_norm_derivatives_continuous_on {X V W : ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_log_height_nonneg_3 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (X z)) :
    ContinuousOn (fun z => norm_ratio_first_order_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => norm_ratio_second_order_coeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => norm_ratio_remainder_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => norm_ratio_first_order_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => norm_ratio_second_order_coeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => norm_ratio_remainder_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) z := by
    intro z hz
    have h0 : squared_norm_sum_main_multivariable_approximation (X z) ≠ 0 := (h_log_height_nonneg_3 z hz).ne'
    have k_nonneg : (squared_norm_sum_main_multivariable_approximation (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have variable_in_iterated_poly_has_degree_one : ContinuousAt X z := (hX z hz).continuousAt
    have base_exp_two_b_pow_b : ContinuousAt V z := (hV z hz).continuousAt
    have power_of_two_bound_approximation_framework : ContinuousAt W z := (hW z hz).continuousAt
    have deriv_continuous : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have h_deriv_continuous_at : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have h_deriv_continuous : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have w_field := norm_continuous_at_composition variable_in_iterated_poly_has_degree_one
    have norm_continuous_comp := norm_continuous_at_composition deriv_continuous
    have h_inner_product_cont := inner_product_continuous_at_main_multivariable_approximation variable_in_iterated_poly_has_degree_one base_exp_two_b_pow_b
    have h_continuous_at_6 := inner_product_continuous_at_main_multivariable_approximation variable_in_iterated_poly_has_degree_one power_of_two_bound_approximation_framework
    have d1 := inner_product_continuous_at_main_multivariable_approximation deriv_continuous (h_deriv_continuous_at.sub (ca'.smul variable_in_iterated_poly_has_degree_one))
    have d2 := inner_product_continuous_at_main_multivariable_approximation deriv_continuous (h_deriv_continuous.sub (ca'.smul base_exp_two_b_pow_b))
    have cn : ContinuousAt (fun x => (squared_norm_sum_main_multivariable_approximation (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp w_field
    have cp : ContinuousAt (fun x => (squared_norm_sum_main_multivariable_approximation (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp norm_continuous_comp
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold norm_ratio_first_order_coeff
      exact ((continuousAt_const.mul d1).div cn k_nonneg).sub
        (((continuousAt_const.mul cp).mul h_inner_product_cont).div (cn.pow 2) (pow_ne_zero 2 k_nonneg))
    · unfold norm_ratio_second_order_coeff
      exact ((((continuousAt_const.mul d2).div cn k_nonneg).sub
        (((continuousAt_const.mul d1).mul h_inner_product_cont).div (cn.pow 2) (pow_ne_zero 2 k_nonneg))).add
        (((continuousAt_const.mul cp).mul (h_inner_product_cont.pow 2)).div (cn.pow 3) (pow_ne_zero 3 k_nonneg))).sub
        (((continuousAt_const.mul cp).mul h_continuous_at_6).div (cn.pow 2) (pow_ne_zero 2 k_nonneg))
    · unfold norm_ratio_remainder_coeff normalized_schur_complement
      refine ContinuousAt.div ?_ w_field h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ norm_continuous_comp)
      · exact norm_continuous_at_composition ((h_deriv_continuous_at.sub (ca'.smul variable_in_iterated_poly_has_degree_one)).sub ((h_inner_product_cont.div cn k_nonneg).smul deriv_continuous))
      · exact ((w_field.mul (norm_continuous_at_composition base_exp_two_b_pow_b)).sub (h_inner_product_cont.norm.pow 2)).div (w_field.pow 2) (pow_ne_zero 2 h0)
    · exact norm_continuous_comp.div w_field h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma continuous_on_implies_integrable_on {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma deriv_integrable_analytic {f : ℂ → complex_vector_main_multivariable_approximation N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨continuous_on_implies_integrable_on (squared_norm_continuous_on_complex_vectors.comp_continuousOn c),
    continuous_on_implies_integrable_on ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma integral_deriv_bound {T : ℝ} {f : ℂ → complex_vector_main_multivariable_approximation N} (hf : analytic_bounded_on_unit_ball T f) :
    ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := deriv_integrable_analytic hf.1
  calc ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => variance_le_norm_sq _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma circle_average_linearity (b : ℝ) (w_second z_second : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * w_second).re + (t ^ 2 * z_second).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * w_second + t ^ 2 * z_second with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * w_second).re + (t ^ 2 * z_second).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma deriv_polynomial_combination {X V W R Y : ℂ → complex_vector_main_multivariable_approximation N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z coeff_complex_height_bound).differentiableAt.hasDerivAt.add ((hV z coeff_complex_height_bound).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z coeff_complex_height_bound).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z coeff_complex_height_bound).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma exponential_weighted_deriv_integral_formula (a : ℂ → ℂ) (Y : ℂ → complex_vector_main_multivariable_approximation N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    winding_number_integral (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv Y z - (t * deriv a z) • Y z) / squared_norm_sum_main_multivariable_approximation (Y z) := by
  unfold winding_number_integral
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, norm_sq_smul_norm_sq_properties_and_scaling]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma continuous_on_exponential_weighted_on_sphere {ρ s : ℝ} {Y : ℂ → ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_lt_rho : s < ρ) :
    ContinuousOn (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → complex_vector_main_multivariable_approximation N := fun p => Y p.1 p.2 with h_theta_zero_linear
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have homogeneous_poly_deriv_at_zero : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => squared_norm_sum_main_multivariable_approximation (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / squared_norm_sum_main_multivariable_approximation (F q) with h_zero
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have fderiv_continuous : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (squared_norm_continuous_on_complex_vectors.continuousAt.comp_continuousWithinAt (fderiv_continuous.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (squared_norm_continuous_on_complex_vectors.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (norm_sq_ne_zero (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, range_bdd_above⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have h_sub := hsub t ht
    simp only
    rw [exponential_weighted_deriv_integral_formula a (Y t) t (fun z hz => (homogeneous_poly_deriv_at_zero t h_sub z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [h_zero, h_theta_zero_linear, (homogeneous_poly_deriv_at_zero t h_sub z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => range_bdd_above (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem cone_exponential_average_bound_main_multivariable_approximation_3 : cone_exponential_average_bound_main_multivariable_approximation_2 := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with m_def
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, h_diff_determinant⟩ := norm_ratio_taylor_bound N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, h_second_component_4⟩ := hs
  have h_lt_rho : s < ρ := lt_of_lt_of_le h_second_component_4 (min_le_left _ _)
  have h_s_le_s0 : s ≤ s₀ := (lt_of_lt_of_le h_second_component_4 ((min_le_right _ _).trans (min_le_left _ _))).le
  have h_s_q_le_eta : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le h_second_component_4 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha h_17
  obtain ⟨h_extra_hypothesis_5, h_witness_72, h_extra_bound_3, h_good_structure_bound⟩ := hF
  obtain ⟨h_decomp_10, W, R, h_bound_74, hR⟩ := hY
  have h_log_height_nonneg_3 : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ squared_norm_sum_main_multivariable_approximation (X z) := fun z hz =>
    cone_norm_lower_bound_main_multivariable_approximation ⟨h_extra_hypothesis_5, h_witness_72, h_extra_bound_3, h_good_structure_bound⟩ hz
  have h_pos_x : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (X z) := fun z hz => hm.trans_le (h_log_height_nonneg_3 z hz)
  have hcont : ContinuousOn (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    continuous_on_exponential_weighted_on_sphere (fun t ht z hz => ⟨(h_decomp_10 t ht z hz).1, (h_decomp_10 t ht z hz).2.1⟩) ha h_lt_rho
  have hint : CircleIntegrable (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := analytic_norm_derivatives_continuous_on h_witness_72.1 hV.1 h_bound_74.1 ha h_pos_x
  set w_second : ℂ := ∫ z in ball (0 : ℂ) 1, norm_ratio_first_order_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set z_second : ℂ := ∫ z in ball (0 : ℂ) 1,
    norm_ratio_second_order_coeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := winding_number_integral X + s ^ 2 * (cone_integral_curvature X V a + η) with hb
  have block_sign_matrix : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => norm_ratio_first_order_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    continuous_on_implies_integrable_on hc₁
  have hI₂ : IntegrableOn
      (fun z => norm_ratio_second_order_coeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    continuous_on_implies_integrable_on hc₂
  have hI₃ : IntegrableOn (fun z => norm_ratio_remainder_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    continuous_on_implies_integrable_on hc₃
  have hI₀ : IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z)) (ball 0 1) :=
    continuous_on_implies_integrable_on hc₀
  have h_deriv_intbl : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    continuous_on_implies_integrable_on ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (winding_number_integral fun z => exp (-t * a z) • Y t z) ≤
      b + (t * w_second).re + (t ^ 2 * z_second).re := by
    intro t ht
    have height_one_spectrum_of_maximal : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have h_sub : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, height_one_spectrum_of_maximal]; exact h_lt_rho
    obtain ⟨hRb, term_zveexh, -, -⟩ := hR t h_sub
    have h_diff_at_7 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((h_decomp_10 t h_sub z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [exponential_weighted_deriv_integral_formula a (Y t) t h_diff_at_7 block_sign_matrix]
    have hIS := deriv_integrable_analytic h_witness_72.1
    have h_deriv_integrable_2 := deriv_integrable_analytic hV.1
    have h_deriv_integrable := deriv_integrable_analytic h_bound_74.1
    have hIR := deriv_integrable_analytic hRb.1
    have existence_special_eigenvector : ∀ z ∈ ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv (Y t) z - (t * deriv a z) • Y t z) / squared_norm_sum_main_multivariable_approximation (Y t z) ≤
        squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) + (t * norm_ratio_first_order_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * norm_ratio_second_order_coeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * norm_ratio_remainder_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (squared_norm_sum_main_multivariable_approximation (deriv X z) + squared_norm_sum_main_multivariable_approximation (deriv V z) + squared_norm_sum_main_multivariable_approximation (deriv W z) + squared_norm_sum_main_multivariable_approximation (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have coeff_complex_height_bound := ball_subset_closedBall hz
      rw [deriv_polynomial_combination t h_witness_72.1 hV.1 h_bound_74.1 hRb.1 term_zveexh hz, term_zveexh z coeff_complex_height_bound]
      exact h_diff_determinant _ _ _ _ _ _ _ _ _ _ (h_witness_72.2.1 z coeff_complex_height_bound) (hV.2.1 z coeff_complex_height_bound) (h_bound_74.2.1 z coeff_complex_height_bound) (hRb.2.1 z coeff_complex_height_bound)
        (h_log_height_nonneg_3 z coeff_complex_height_bound) (height_one_spectrum_of_maximal ▸ h_s_le_s0)
    have hasFDeriv_re_of_hasDerivAt : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv (Y t) z - (t * deriv a z) • Y t z) / squared_norm_sum_main_multivariable_approximation (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) +
            (t * norm_ratio_first_order_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * norm_ratio_second_order_coeff (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * norm_ratio_remainder_coeff (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (squared_norm_sum_main_multivariable_approximation (deriv X z) + squared_norm_sum_main_multivariable_approximation (deriv V z) + squared_norm_sum_main_multivariable_approximation (deriv W z) + squared_norm_sum_main_multivariable_approximation (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add h_deriv_integrable_2.1).add h_deriv_integrable.1).add hIR.1).add h_deriv_intbl)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball existence_special_eigenvector
      _ = winding_number_integral X + (t * w_second).re + (t ^ 2 * z_second).re + ‖t‖ ^ 2 * cone_integral_curvature X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv X z)) + (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv W z)) + (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, hasFDeriv_re_of_hasDerivAt t _ hI₁, hasFDeriv_re_of_hasDerivAt (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact h_deriv_integrable_2.1 | exact h_deriv_integrable.1 | exact hIR.1 | exact h_deriv_intbl
            | exact hIS.1.add h_deriv_integrable_2.1 | exact (hIS.1.add h_deriv_integrable_2.1).add h_deriv_integrable.1 | exact ((hIS.1.add h_deriv_integrable_2.1).add h_deriv_integrable.1).add hIR.1
            | exact (((((hIS.1.add h_deriv_integrable_2.1).add h_deriv_integrable.1).add hIR.1).add h_deriv_intbl)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * w_second).re + (t ^ 2 * z_second).re := by
          have h1 := integral_deriv_bound h_witness_72
          have h2 := integral_deriv_bound hV
          have h3 := integral_deriv_bound h_bound_74
          have h4 := integral_deriv_bound hRb
          rw [height_one_spectrum_of_maximal, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv X z)) + (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv W z)) + (∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have reduction_coordinate_height_dichotomy : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left h_s_q_le_eta (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => winding_number_integral fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * w_second).re + (t ^ 2 * z_second).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := circle_average_linearity b w_second z_second s

end bounded_height_framework.main_multivariable_approximation
