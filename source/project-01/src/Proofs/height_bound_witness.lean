import Proofs.integral_closure_equiv
import Proofs.number_field_basis_approx

namespace abelian_variety_classification

open matrix_quadratic_forms_2.solution_search_encoding

theorem witness_construction_under_height_bound {e C} (h : elimination_height_bounds.determinant_height_bound_statement e C) : fiber_partition_property fun T δ b => .some (finset_with_shifted_params T e C δ b) :=
  algorithm_correctness fun K _ n β T t δ b o i => ⟨_, Part.mem_some _, basis_integral_element_approximation_solution_search_encoding_3 e C h K n β T t δ b o i⟩

end abelian_variety_classification
