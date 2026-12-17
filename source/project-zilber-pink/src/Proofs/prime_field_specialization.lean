module
public import Proofs.orthogonal_pair_z_function
public import Proofs.lattice_projection_contraction
public import Proofs.joint_measure_shifts

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

def prime_field_construction (P : Nat.Primes) : chain_threshold_structure (algebraic_closure_zmod P) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  chain_threshold_structure.main_conclusion_under_induction (algebraic_closure_zmod P) P.1

theorem prime_construction_zeroth_eq_one (P : Nat.Primes) : (prime_field_construction P).Q 0 = 1 := by
  simp [chain_threshold_structure.Q]

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

def field_specialization_construction (c : step_function_structure_matrix_step_filtration_foundations M) : martingale_type_via_monotone_linear_growth (prime_field_construction P) R := (Z.field_construction_from_M c).martingale_from_chain (prime_field_construction P) 0

theorem specialization_eval_commutes_scaled_section_coefficient_bounds (c : step_function_structure_matrix_step_filtration_foundations M) (s : OnePoint (algebraic_closure_zmod P)) : (Z.field_specialization_construction c).box_sum_over_finite_set s = Z.filtration_from_basis c (scaled_y0 s) := by
  unfold field_specialization_construction
  rw [step_function_structure_matrix_step_filtration_foundations.lattice_point_projection_formula]
  cases s <;> rfl

theorem specialization_commutes (c : step_function_structure_matrix_step_filtration_foundations M) (s : OnePoint (algebraic_closure_zmod P)) (z : R.F) :
    martingale_type_via_monotone_linear_growth.derivation_image s z (Z.field_specialization_construction c) = (Z.field_construction_from_M c).derivation_image (one_point_matrix_matrix_step_filtration_foundations s) z := by
  unfold field_specialization_construction
  rw [step_function_structure_matrix_step_filtration_foundations.one_point_map_eval_eq_scaled_div, prime_construction_zeroth_eq_one, one_smul, NNReal.coe_one, div_one]
  cases s <;> rfl

theorem specialization_degree_bound_scaled_section_coefficient_bounds (c : step_function_structure_matrix_step_filtration_foundations M) : (Z.field_specialization_construction c).martingale_integrable ∧ (Z.field_specialization_construction c).digit_weighted_with_piecewise_gamma ≤ (Z.field_construction_from_M c).digit_weighted_with_piecewise_gamma := by
  have h := (Z.field_construction_from_M c).constructed_map_properties (Λ := prime_field_construction P) 0
  rw [prime_construction_zeroth_eq_one, NNReal.coe_one, div_one] at h
  exact h

theorem one_point_coord_nonzero (s : OnePoint (algebraic_closure_zmod P)) : scaled_y0 s ≠ 0 := by
  cases s <;> simp [scaled_y0]

theorem specialization_eq_scaled_section_coefficient_bounds_2 (c : step_function_structure_matrix_step_filtration_foundations M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : (Z.field_specialization_construction c).measure_m_equals_opaque_constant = (c.box_sum_over_finite_set p).measure_m_equals_opaque_constant := by
  rw [← martingale_type_via_monotone_linear_growth.projection_of_projection (Z.field_specialization_construction c) OnePoint.infty, specialization_eval_commutes_scaled_section_coefficient_bounds]
  exact Z.z_function_equality c (one_point_coord_nonzero _) hp

theorem specialization_eq_scaled_section_coefficient_bounds_3 (c : step_function_structure_matrix_step_filtration_foundations M) {p : 𝔽 × 𝔽} (hp : p ≠ 0) : p_adic_norm_formula (Z.field_specialization_construction c) = p_adic_norm_formula (c.box_sum_over_finite_set p) := by
  rw [← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 (Z.field_specialization_construction c) OnePoint.infty]
  have h : p_adic_norm_formula ((Z.field_specialization_construction c).box_sum_over_finite_set OnePoint.infty) ^ 2 = p_adic_norm_formula (c.box_sum_over_finite_set p) ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, martingale_type_via_monotone_linear_growth.projection_of_projection, Z.specialization_eq_scaled_section_coefficient_bounds_2 c hp]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h

end reduction_data_field_valuation_galois
end additive_combinatorics_sieve.Field
