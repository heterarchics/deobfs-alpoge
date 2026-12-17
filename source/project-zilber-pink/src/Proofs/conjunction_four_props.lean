import Proofs.lattice_character_construction
import Proofs.bounded_field_degree_2
import Proofs.bounded_prime_height
import Proofs.conjunction_key_props
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition valuation_embedding_lifting
open frobenius_lift_framework (graded_structure)
open algebraic_group_decomposition.differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2)
open LT.A (fixed_weight_structure)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {H : graded_structure D.n l} {P : sq_matrix D.n ℂ}
theorem conjunction_of_four_props_theorem : conjunction_of_four_key_props :=
  fun w product_height fiber_norm_scaling => fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_prime_height_bound (F_divisibility_and_fixed_point w product_height fiber_norm_scaling) (fast_growing_bounds_algebraic.algebraic_group_decomposition.opaque_relation_index_33 w)
end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
