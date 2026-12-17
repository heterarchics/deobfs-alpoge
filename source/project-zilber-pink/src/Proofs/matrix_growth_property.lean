import Proofs.bounded_integer_conjectures
import Proofs.fibonacci_growth_bounds
import Proofs.quadratic_form_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.ackermann_dominating_class

theorem matrix_property_from_growth {F : ℕ → ℕ} (g : fast_growing_bounds_algebraic.fast_growing_structure F) (o : almost_complex_lattice_automorphic.evaluation_subspace.frame_existence_statement_frame_derivation_lift) : fast_growing_bounds_algebraic.M.frame_existence_statement_frame_derivation_lift (fast_growing_bounds_algebraic.iterate_99 F) := fun D R s =>
  fast_growing_bounds_algebraic.algebraic_group_decomposition.existence_of_structured_decomposition_factorial_bound_arithmetic_structure o D s.1 s.2.1.1 ((g.A_j_le_F (R := R) (j := 1)).trans (g.max_bound_bounded_arithmetic_instances_3_2 (R := R) 1))

end almost_complex_lattice_automorphic.evaluation_subspace.ackermann_dominating_class
