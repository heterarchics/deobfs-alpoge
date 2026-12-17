import Proofs.tower_growth_lattice_bound

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V.four_distinct_indices

theorem growth_hierarchy_implies_tower_monotone : implies_witt_vector_valuation_filtration_3_3 := by
  intro f_is_additive d b b' h
  exact ((f_is_additive d).1.1.iterate (9 ^ 3)) h

end bounded_height_framework_2.witt_vector_valuation_filtration
