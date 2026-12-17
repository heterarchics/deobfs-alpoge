import Proofs.tower_growth_lattice_bound

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V.four_distinct_indices

theorem growth_hierarchy_implies_tower_self_le : implies_witt_vector_valuation_filtration_3_2 := by
  intro f_is_additive d b
  have h := ((f_is_additive d).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors d) (f_is_additive d).1).1 0 (9 ^ 3) b b (Nat.zero_le _) le_rfl
  exact h

end bounded_height_framework_2.witt_vector_valuation_filtration
