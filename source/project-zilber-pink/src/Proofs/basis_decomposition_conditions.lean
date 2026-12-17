import Proofs.growth_function_iteration
import Proofs.bounded_approximation_2

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix
variable {F : Sc}
theorem main_conclusion_lie_algebra_intertwining (h : coefficient_data_from_nonempty F) : extension_without_nonempty_condition F := h.1
theorem nat_literal_bound (h : bounded_fiber_count_basis_existence_decomposition F) : basis_diagonalization F := h.1
theorem under_hypotheses_basis_existence_decomposition (h : coefficient_data_from_nonempty F) (D : data_bundle_almost_complex_lattice_automorphic) (R : ℕ) (s : bounded_integral_element_bounded_integrality D R) (m : W.irreducibility_and_nonzero D) (c : ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) : irreducible_triple_structure.auxiliary_structure_for_height_bound D (F R) :=
  h.2 D R s m c
end fast_growing_bounds_algebraic.basis_existence_decomposition
