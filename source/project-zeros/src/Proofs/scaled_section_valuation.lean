module
public import Proofs.prime_field_specialization
public import Proofs.martingale_eval_projection

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

def scaled_section_scaled_section_coefficient_bounds (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) : martingale_type_via_monotone_linear_growth (prime_field_construction P) R := ((k : ℝ≥0) * a₀)⁻¹ • Z.field_specialization_construction c

theorem scaled_section_eval (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (algebraic_closure_zmod P)) :
    (Z.scaled_section_scaled_section_coefficient_bounds c k a₀).support_pair s = ((k : ℝ≥0) * a₀)⁻¹ • Z.filtration_from_basis c (def_height_bounds_and_constructions_3 s) := by
  simp only [scaled_section_scaled_section_coefficient_bounds, martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice, Z.specialization_eval_commutes_scaled_section_coefficient_bounds]

theorem scaled_section_pairing (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) (s : OnePoint (algebraic_closure_zmod P)) (z : R.F) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension s z (Z.scaled_section_scaled_section_coefficient_bounds c k a₀) = martingale_type_via_monotone_linear_growth.lipschitz_extension s z (Z.field_specialization_construction c) / ((k : ℝ) * a₀) := by
  rw [scaled_section_scaled_section_coefficient_bounds, martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, div_eq_inv_mul]
  push_cast
  ring

theorem scaled_section_norm (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) :
    norm_from_origin (Z.scaled_section_scaled_section_coefficient_bounds c k a₀) = norm_from_origin (Z.field_specialization_construction c) / ((k : ℝ) * a₀) := by
  rw [scaled_section_scaled_section_coefficient_bounds, norm_smul_nnreal, div_eq_inv_mul]
  push_cast
  ring

theorem scaled_section_has_property (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) : (Z.scaled_section_scaled_section_coefficient_bounds c k a₀).martingale_integrable := by
  unfold martingale_type_via_monotone_linear_growth.martingale_integrable
  rw [scaled_section_scaled_section_coefficient_bounds, martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Z.specialization_degree_bound_scaled_section_coefficient_bounds c).1

theorem scaled_section_valuation (c : step_function_structure_matrix_step_filtration_foundations M) (k : ℕ) (a₀ : ℝ≥0) :
    (Z.scaled_section_scaled_section_coefficient_bounds c k a₀).sup_value = (Z.field_specialization_construction c).sup_value / ((k : ℝ) * a₀) := by
  unfold martingale_type_via_monotone_linear_growth.sup_value
  rw [scaled_section_scaled_section_coefficient_bounds, martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul, ENNReal.coe_toReal, div_eq_inv_mul]
  push_cast
  ring

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
