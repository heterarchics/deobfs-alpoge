import Proofs.auxiliary_growth_bound
import Proofs.height_lower_bound_auxiliary
import Proofs.adic_approximation_final
import Proofs.dehomogenize_homogeneous_poly
import Proofs.normalized_bounds
import Proofs.height_bound_inequalities_2
import Proofs.geometric_sum_height_bounds
import Proofs.power_sum_coefficient_bounds
import Proofs.homogeneous_degree_bounds
import Proofs.diophantine_approx_gaps
import Proofs.poly_map_commutes
import Proofs.witt_vector_units
import Proofs.witt_vector_nonvanishing

namespace bounded_height_framework.height_bound_framework

theorem piSum_of_families : field_structure_main_convergence :=
  theorem_implication_chain_asserted main_bound_proposition_zero_holds main_bound_proposition_general_instance parameter_size_constraints_hold complexity_bound_B main_theorem_28 main_result_122 witt_vector_section_named witt_vector_nonvanishing_main

theorem diophantine_approximation_bound_height_bound_framework_4 {B block_size_eq coeff_lift_surjective kf : ℕ → ℕ} {s q : ℕ} (hB : finite_type_bound_property B) (hO : oracle_property block_size_eq)
    (hc : uniform_existence_property q s coeff_lift_surjective kf) (hq : 3 ≤ q) (d t : ℕ) :
    height_lower_bound_property_height_bound_framework_4 d q (1 / (t + 1)) (nested_nat_function_composition combined_degree_bound_root_height_bounds_3 B block_size_eq s coeff_lift_surjective kf d q t) :=
  main_growth_bound_height_bound_framework_4 piSum_of_families height_lower_bound_instance polynomial_data_structure.final_result_instance homogeneous_witt_poly_factorization parameter_size_constraints_hold hB hO hc hq d t

end bounded_height_framework.height_bound_framework
