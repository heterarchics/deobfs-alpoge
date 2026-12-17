module
public import Proofs.prime_field_specialization
public import Proofs.field_conductor_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem zeta_valuation_plus_sum_le_original (c : step_function_structure_matrix_step_filtration_foundations M) (V : Finset (OnePoint (algebraic_closure_zmod P))) (q : ℕ) :
    (Z.field_specialization_construction c).digit_weighted_with_piecewise_gamma + ∑ x ∈ V, Z.integrated c x q ≤ c.digit_weighted_with_piecewise_gamma := by
  have h1 := Z.counting_estimate_sieve c V q
  have h2 := (Z.specialization_degree_bound_scaled_section_coefficient_bounds c).2
  linarith

theorem zeta_valuation_le_original (c : step_function_structure_matrix_step_filtration_foundations M) : (Z.field_specialization_construction c).digit_weighted_with_piecewise_gamma ≤ c.digit_weighted_with_piecewise_gamma := by
  simpa using Z.zeta_valuation_plus_sum_le_original c ∅ 0

end reduction_data_field_valuation_galois
end additive_combinatorics_sieve.Field
