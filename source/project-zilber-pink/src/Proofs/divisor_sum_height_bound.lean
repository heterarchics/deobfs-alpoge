module
public import Proofs.prime_field_specialization
public import Proofs.entropy_valuation_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations Filter

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem divisor_sum_bound_at_point {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (s : OnePoint (algebraic_closure_zmod P)) (y : M.F) :
    ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion ((Z.field_specialization_construction D.prime_power_vanishing).box_sum_over_finite_set s) (Z.field_map y) := by
  rw [Z.specialization_eval_commutes_scaled_section_coefficient_bounds]
  exact Z.entropy_sum_bound_additive_combinatorics_sieve D (one_point_coord_nonzero s) y

theorem divisor_sum_bound_global {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) (y : M.F) :
    ∑ v, fin_sum_inclusion (D.z v) y ≤ fin_sum_inclusion (Z.field_specialization_construction D.prime_power_vanishing) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction P) (Z.field_map y)) := by
  haveI : Infinite (OnePoint (algebraic_closure_zmod P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (martingale_type_via_monotone_linear_growth.projection_tendsto (Z.field_specialization_construction D.prime_power_vanishing) (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (prime_field_construction P) (Z.field_map y)))
    (Eventually.of_forall fun s => ?_)
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity]
  exact Z.divisor_sum_bound_at_point D s y

end reduction_data_field_valuation_galois
end additive_combinatorics_sieve.Field
