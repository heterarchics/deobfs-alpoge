import Proofs.block_diag_reindex
import Proofs.block_matrix_bilinear_swap

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.LT.block_matrix_bilinear
open Matrix Complex matrix_quadratic_form_bounds

variable {g₁ r₁ g r : ℕ}

theorem pairing_additivity (h4 : complex_conjugation_axioms) (s : triplet_structure (g₁ + r₁)) (T : triplet_structure (g + r)) (hX : combine_integrals s T ∈ extended_siegel_domain (g₁ + g) (r₁ + r)) :
    to_onnf_abbrev (combine_integrals s T) = map_finset_sum_matrix (to_onnf_abbrev s) (to_onnf_abbrev T) :=
  prod_additive h4 ((mem_set_block_diag_iff s T).1 hX).1 ((mem_set_block_diag_iff s T).1 hX).2 hX

end theta_series_lie_algebra.LT.block_matrix_bilinear
