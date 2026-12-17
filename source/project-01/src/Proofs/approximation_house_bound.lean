import Proofs.dual_ideal_basis_bound
import Proofs.rank_one_number_field

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open Module

theorem approximation_implies_house_bound_algebraic_number_theory_minkowski_3 : approximation_implies_house_bound_algebraic_number_theory_minkowski_2 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact rank_one_basis_product (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact existence_of_special_basis wide reduced h

end bounded_height_framework_2.algebraic_number_theory_minkowski
