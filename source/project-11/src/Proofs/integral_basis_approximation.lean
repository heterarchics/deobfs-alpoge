import Proofs.absolute_logarithm_bounds
import Proofs.matrix_det_norm_bound
import Proofs.number_field_height_witt
import Proofs.discriminant_height_bound
import Proofs.number_field_regulator_bound

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open NumberField Module
open number_field_height_witt (cubic_degree_bound_number_field_height_witt number_field_power_basis_structure number_field_integral_basis_existence)

theorem existence_of_integral_basis_data (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      number_field_power_basis_structure F d θ f Δ co :=
  number_field_integral_basis_existence F d hd

theorem uniform_approximation_bound_height_function_properties (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ bounded_height_framework.height_bound_monomial_system.log_house y ≤ bounded_height_framework.negation_vector m + C * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  refine ⟨2 * d * cubic_degree_bound_number_field_height_witt d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := existence_of_integral_basis_data F d hd
  have hθ : bounded_height_framework.height_bound_monomial_system.log_house θ ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
      hT.log_house_bound_house_infinite_place_bounds
  have h_delta_m_ne_zero : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.product_expansion_via_structure_constants x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have log_height_bound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      bounded_height_framework.height_bound_monomial_system.log_house ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ bounded_height_framework.negation_vector Δ + bounded_height_framework.negation_vector m + d * bounded_height_framework.height_bound_monomial_system.log_house θ := by
    intro a _
    have hr : bounded_height_framework.negation_vector (co x a % (Δ * m)) ≤ bounded_height_framework.negation_vector (Δ * m) := by
      refine log_abs_monotone ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ h_delta_m_ne_zero)]
      exact_mod_cast (Int.emod_lt _ h_delta_m_ne_zero).le
    have house_pow_le_pow_house : (a : ℝ) * bounded_height_framework.height_bound_monomial_system.log_house θ ≤ d * bounded_height_framework.height_bound_monomial_system.log_house θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (log_house_nonneg θ)
    linarith [max_abs_log_smul_le_add (co x a % (Δ * m)) (θ ^ (a : ℕ)), abs_log_mul_le_add Δ m,
      multivariate_polynomial_homogeneous.weil_height_bounds_2.log_house_pow_le θ a]
  have hsum := max_abs_log_sum_le _ _ (by positivity [floor_nonneg_2 Δ, floor_nonneg_2 m, log_house_nonneg θ]) log_height_bound
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have log_height_division_bound := multivariate_polynomial_homogeneous.weil_height_bounds_2.valuation_quotient_bound_weil_height_bounds (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, multivariate_polynomial_homogeneous.weil_height_bounds_2.height_int_coe] at log_height_division_bound
  have hΔ : bounded_height_framework.negation_vector Δ ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
      hT.negation_bound_2
  have hD : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := unit_lower_bound
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [floor_nonneg_2 Δ, mul_le_mul_of_nonneg_left hΔ moller_character_formula, mul_le_mul_of_nonneg_left hθ moller_character_formula]

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
