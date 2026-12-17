import Proofs.witt_vector_lifting
import Proofs.asymptotic_ratio_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski

theorem main_result_266 (row_at_label : witt_vector_character_sum) (levels : bool_indexed_selection) (comm : prop_condition_on_n_up)
    (step_bound_transfer : prop_condition_on_n_addition_universally_quantified) (submodule_family_from_aux : smul_limit_convergence) (recursive_finset : full_hypothesis_bundle_witt_vector_fundamentals) (standard : zmod_lift_discrete_transform)
    (move : character_sum_invariance) (main_result_dense_subring_extension_property : hyp_one_meet_low) : leaf_hypothesis :=
  fun lim => standard (recursive_finset lim row_at_label (levels move main_result_dense_subring_extension_property) (asymptotic_ratio_from_step_bounds comm step_bound_transfer submodule_family_from_aux))

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
