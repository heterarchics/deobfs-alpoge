module

public import Proofs.height_function_structure
public import Proofs.zero_locus_retraction
public import Proofs.cone_group_actions
public import Proofs.lattice_lift_preimage
public import Proofs.ext_galois_module_lifting
public import Proofs.permutation_renaming_unpair
public import Proofs.bilinear_form_projection

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.bilinear_form_projection_lower_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bilinear_form_lower_bound_bilinear_form_projection_lower_bound_2 (h : Ext L) {y z : h.W.M.F} (hy : y.step_mean = 0) (hz : is_zero_element z) {J : Finset pair_index_type_entropy_decomposition_determinant}
    (left_kernel_of_one_minus_eps : support_function_maximizer_membership J) (hzJ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z) :
    -(norm_from_origin (proj_onto_set y) * norm_from_origin z) ≤ inner_product_form ((construct_from_ext h).φ y) z :=
  bilinear_form_lower_bound_bilinear_form_projection_lower_bound_3 h left_kernel_of_one_minus_eps hzJ y

end spectral_character_approximation.matroid_extension.bilinear_form_projection_lower_bound
