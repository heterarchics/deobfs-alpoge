import Proofs.resultant_norm_ring_hom
import Proofs.house_norm_bounds
import Proofs.matrix_determinant_bound_2
import Proofs.formal_derivative_properties
import Proofs.counting_function_homogeneity
import Proofs.height_nonnegativity_bounds
import Proofs.poly_coefficient_map_commute
import Proofs.divisibility_lower_bounds
import Proofs.shift_eval_degree_bound

namespace bounded_height_framework.D

theorem diophantine_composition_bound {cm int_to_rat_coe cg ci : ℕ → ℕ → ℕ → ℕ} (hm : height_approximation_statement cm) (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe)
    (hg : rank_preservation_statement → resultant_map_commutes_statement → resultant_height_bound_statement degree_bound_formula_root_height_bounds_3_3 → p_adic_gcd_degree_bound_statement cg) (hi : p_adic_irreducibility_statement ci) :
    main_reduction_property_root_height_bounds_3 (combined_degree_bound_root_height_bounds_3 (combined_height_function cm int_to_rat_coe) (combined_counting_function cg ci) (degree_bound_formula_root_height_bounds_3_2 degree_bound_formula_root_height_bounds_3_3)) :=
  main_diophantine_result_root_height_bounds_3 (hm := hm) (hq := hq) (hr := resultant_map_commutes_root_height_bounds_3) (hs := degree_bound_formula_satisfies_predicate)
    (h_coeff_eq_11 := fun hm hq => combined_function_satisfies_property hm hq) (h2 := rank_preservation_via_bounded_house) (hk := irreducible_separability_statement_root_height_bounds_3_3)
    (hg := hg) (hw := valuation_factor_preservation_result) (hi := fun _ _ _ _ _ => hi)
    (h_g3_fixed := fun hg hi => combined_satisfies_property hg hi) (h4 := auxiliary_inequality_system_application _ _ _)
    (h_rank_bound := fun hr hs => auxiliary_bound_under_height_hypotheses hr hs)

end bounded_height_framework.D
