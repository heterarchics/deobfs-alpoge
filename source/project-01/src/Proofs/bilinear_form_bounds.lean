import Proofs.local_height_subadditivity_2

namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility

theorem assembly_inequality_result (assemble : height_formula_implication) (le : local_height_upper_bound) (wronskian_to_basis_cond : norm_log_sum_formulas) : bilinear_form_nonneg_bounded_bilinear_form_box_bounds :=
  assemble le wronskian_to_basis_cond

theorem summability_bound_result (assemble : sum_log_pointwise_comparison) (type_alias_identity : b_map_preserves_meet) (summable : summable_log_times_b)
    (h_intro_var_33 : summable_log_times_b → partial_sum_bound_local_height_subadditivity) (sup : summable_log_times_b → ennreal_to_real_bound)
    (inf : b_map_preserves_meet → summable_log_times_b → rel_subadditive_lattice_bounds) (lower : summable_log_times_b → rel_decomposition_difference_bounds) (wronskian_to_basis_cond : norm_log_sum_formulas) :
    bilinear_form_submodular_bound :=
  assemble (sup summable) (inf type_alias_identity summable) (lower summable) wronskian_to_basis_cond (h_intro_var_33 summable)

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
