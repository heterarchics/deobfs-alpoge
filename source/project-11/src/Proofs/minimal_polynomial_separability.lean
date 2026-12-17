import Proofs.local_coefficient_vanishing

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

theorem minimal_polynomial_irreducible_char_p_frobenius_coefficients {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) : v_degree_decomposition_property (finsupp_valuation k x) := by
  obtain ⟨ω, hω, -⟩ := exists_linear_map_with_valuation_property hx
  exact hω.implies_valuation_derivation_degree

theorem minimal_polynomial_degree_and_separability {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) :
    (finsupp_valuation k x).degree = 2 * (genus k F : ℤ) - 2 ∧ bounded_dimension (finsupp_valuation k x) = genus k F :=
  (minimal_polynomial_irreducible_char_p_frobenius_coefficients hx).field_extension_degree

theorem module_finrank_formula {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus k F) :
    (Module.finrank k (def_zsmul_submodule k x n) : ℤ) = (2 * n - 1) * ((genus k F : ℤ) - 1) := by
  obtain ⟨total_coeff_degree, -⟩ := minimal_polynomial_degree_and_separability hx
  have h_r_le_r_prime := minimal_polynomial_irreducible_char_p_frobenius_coefficients hx ((n : ℤ) • finsupp_valuation k x)
  have hsub : finsupp_valuation k x - (n : ℤ) • finsupp_valuation k x = (1 - (n : ℤ)) • finsupp_valuation k x := by
    rw [sub_smul, one_smul]
  have hneg : (finsupp_valuation k x - (n : ℤ) • finsupp_valuation k x).degree < 0 := by
    rw [hsub, map_zsmul, total_coeff_degree, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (genus k F : ℤ) - 2 := by omega
    nlinarith
  have house_zero_eq_zero_house_function_and_theta_polynomials : bounded_dimension (finsupp_valuation k x - (n : ℤ) • finsupp_valuation k x) = 0 := by
    rw [bounded_dimension, negative_degree_divisor_is_bot hneg, finrank_bot]
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, map_zsmul, total_coeff_degree, smul_eq_mul] at h_r_le_r_prime
  change (bounded_dimension ((n : ℤ) • finsupp_valuation k x) : ℤ) = _
  push_cast at h_r_le_r_prime
  linear_combination h_r_le_r_prime

end multivariate_polynomial_homogeneous.valuation_trace_derivations

end

end
