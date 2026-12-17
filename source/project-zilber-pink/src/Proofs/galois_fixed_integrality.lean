import Proofs.bounded_field_degree
import Proofs.adic_embedding_diagonalization
import Proofs.lie_lattice_congruence
import Proofs.adic_lifting_frobenius
import Proofs.galois_descent_automorphism

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 fast_growing_bounds_algebraic.gl_scaling_invariance
open almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B (U)
def condition_A : Prop := ∀ R (a : ℂ), growth_param_conditions R → vanishing_ideal_cone_geometry R a → ∃ c ≤ A 9 R, extract_witness_from_existential_bounded_field_degree_framework (pade_approximation_main.congruence_adic_lifting.algebraic_number_approximation_bound (a := a)) c
def condition_B : Prop := ∀ R (a : ℂ), growth_param_conditions R → vanishing_ideal_cone_geometry R a → ∃ c ≤ A 9 R, extract_witness_from_existential_bounded_field_degree_framework (B.algebraic_number_in_image_for_large_p (a := a)) c
def bounded_prime_gap_conjecture : Prop := ∀ R (a b : ℂ), growth_param_conditions R → vanishing_ideal_cone_geometry R a → vanishing_ideal_cone_geometry R b → ∃ z : ℂ, vanishing_ideal_cone_geometry (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def adjoin_power_automorphism_condition : Prop := ∀ R (a : ℂ), vanishing_ideal_cone_geometry R a → ∀ σ : ℂ ≃+* ℂ, expressible_by_small_shifted_circuit.stabilizer_of_coloring (.adjoin ℚ {a}) (σ ^ R.factorial)
def matrix_inverse_integrality : Prop := ∀ R n (P : sq_matrix n ℂ), growth_param_conditions R → n ≤ R → (∀ i j, vanishing_ideal_cone_geometry R (P i j)) → vanishing_ideal_cone_geometry (A 9 R) P.det⁻¹ ∧ ∀ i j, vanishing_ideal_cone_geometry (A 9 R) (P⁻¹ i j)

end fast_growing_bounds_algebraic.bounded_field_degree_framework
