import Proofs.number_field_degree_bounds
import Proofs.discriminant_height_bound
import Proofs.number_field_height_witt
import Proofs.matrix_det_norm_bound

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField

private theorem regulator_nonneg_weil_height_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  linarith [Real.log_nonneg h]

private theorem cubic_lower_bound_on_regulator (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ cubic_degree_bound_number_field_height_witt d := by
  unfold cubic_degree_bound_number_field_height_witt
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem linear_lower_bound_on_regulator (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ cubic_degree_bound_number_field_height_witt d := by
  unfold cubic_degree_bound_number_field_height_witt
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem number_field_integral_basis_existence (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      number_field_power_basis_structure F d θ f Δ co := by
  obtain ⟨θ, total_coeff_degree, hθ⟩ := exists_integral_element_small_house_number_field_height_witt F d hd
  obtain ⟨f, h_nat_degree_bound, hfd, bounded_integral_power_and_root, hind, hf⟩ := exists_monic_poly_small_coefficients F d θ hd total_coeff_degree hθ
  obtain ⟨Δ, hΔ, h_bezout, h_last_intro, hypothesis_name⟩ :=
    denominator_clearing_main_lemma F d θ f hd h_nat_degree_bound hfd bounded_integral_power_and_root hind hθ
  choose c hc using hypothesis_name
  have bound_add_diophantine_approximation_bounds_7 (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := regulator_nonneg_weil_height_bounds F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c bound_add_diophantine_approximation_bounds_7,
    { finrank_eq := hd
      monic := h_nat_degree_bound
      natDegree_eq := hfd
      aeval_eq_zero := bounded_integral_power_and_root
      linearIndependent := hind
      two_generator_ideal_integer_bound := h_bezout
      ne_zero := hΔ
      negation_bound_2 := h_last_intro.trans <|
        mul_le_mul_of_nonneg_right (cubic_lower_bound_on_regulator d) hL
      coeff_height_bound := hf
      log_house_bound_house_infinite_place_bounds := hθ.trans <|
        mul_le_mul_of_nonneg_right (linear_lower_bound_on_regulator d) hL
      product_expansion_via_structure_constants := hc
      algebraic_integer_coefficient_log_bound := fun x a =>
        algebraic_integer_coefficient_log_bound F d θ f Δ hd h_nat_degree_bound hfd bounded_integral_power_and_root hind hθ hΔ h_last_intro x (c x) (hc x) a }⟩

end multivariate_polynomial_homogeneous.number_field_height_witt
