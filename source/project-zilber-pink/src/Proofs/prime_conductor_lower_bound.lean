module
public import Proofs.extended_index_valuation
public import Proofs.prime_ideal_factorization_ring_int

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_prime_conductor_bound
open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_lower_bound_field_prime_conductor_bound (p : transcendental_witness L) : 1 ≤ prime_ideal_conductor p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (residue_field_cardinality_field_valuation_galois (RingHom.ker p.1.ι) (prime_in_ker p.1.ι)).1

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_prime_conductor_bound
