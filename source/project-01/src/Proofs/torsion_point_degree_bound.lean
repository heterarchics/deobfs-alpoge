import Proofs.divisibility_finiteness
import Proofs.ideal_saturation_base_case

namespace ideal_saturation_main_theorems

theorem main_result_degree_four : computable_ideal_bound_exists_computable_ideal_enumeration := fun a ha => (property_inductive_step ha (base_case_ideal_saturation_main_theorems_2 a ha)).1

theorem finiteness_and_bounded_coefficients_a1_b0 : main_result_a1_b0 := main_result_degree_four 1 one_pos

theorem base_case_ideal_saturation_main_theorems_4 (a : ℕ) (ha : 0 < a) : homogeneous_valuation_dichotomy a 0 := (property_inductive_step ha (base_case_ideal_saturation_main_theorems_2 a ha)).2

end ideal_saturation_main_theorems
