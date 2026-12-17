module
public import Proofs.galois_data_reduction
public import Proofs.rat_approximation_structure
public import Proofs.weighted_entropy_defs

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def field_element_sum {h : masking_structure L} (ν : h.geometric_data) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b y (ν.n p)

end additive_combinatorics_sieve.Field.field_galois_approximation
