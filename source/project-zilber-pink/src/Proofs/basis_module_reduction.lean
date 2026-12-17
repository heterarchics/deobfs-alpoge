module
public import Proofs.matroid_field_bridge
public import Proofs.step_function_subunit
public import Proofs.step_function_matrix_poly

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

def basis_to_module_map (𝔟 : integral_element_structure M) : compatible_family_truncated_gauge_approximation R := fun e => Z.red (𝔟.b e)

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
