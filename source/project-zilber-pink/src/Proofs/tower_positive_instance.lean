import Proofs.p_adic_specialization_transfer
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic MvPolynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p) {M : ℕ} (N : ℕ) (a a' : matrix_degree_bounded.refined_local_solution_data e.w C e.s M)
  (κ : sq_matrix D.n (contraction_like_map p)) {A : Type} [CommRing A] (j : e.W →+* A)
def tower_positive_condition_instance : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 34)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => main_inductive_structure_p_adic_valuation_galois_2 e
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
