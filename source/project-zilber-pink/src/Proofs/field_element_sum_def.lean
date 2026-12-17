module
public import Proofs.galois_field_data_construction
public import Proofs.witt_vector_rat_approx
public import Proofs.weighted_entropy_sections

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def combine_integrals {h : masking_structure L} (ν : h.geometric_data) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p)

end additive_combinatorics_sieve.Field.field_galois_approximation
