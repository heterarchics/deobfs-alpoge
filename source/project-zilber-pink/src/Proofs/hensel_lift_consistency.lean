import Proofs.congruence_adic_completion
import Proofs.bounded_field_degree_2
import Proofs.frobenius_lift_compatibility
import Proofs.hensel_teichmuller_lift_steps
import Proofs.adic_completeness
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition Filter
open frobenius_lift_framework (graded_structure)
variable {n l m m' p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : matrix_inverse_data n m R} {a' : matrix_inverse_data n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : sq_matrix n A} {π : A}
theorem tale_main_theorem (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) : prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ H μ Λ _ => hensel_lift_structure p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := adic_completeness_from_prime_bound s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨abs_le_one_cases, -, h3⟩ := gl_int_to_matrix_R n l H s
  exact ⟨c0 + c1 + c2 + abs_le_one_cases, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : hensel_lift_structure p H μ Λ) (o : a.base_change_data p H μ Λ) (d : subspace_data_structure p I π)
include K o d
omit K o d
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] (e : p_adic_data_structure D C p) {M : ℕ} {c : matrix_degree_bounded.refined_local_solution_data e.w C e.s M}
omit e in
theorem lift_consistency_property_conclusion (ty : hensel_lift_step2) (nat : hensel_lift_step1) (gl_int_to_matrix_R : matrix_factorization_step2) : lift_consistency_property := fun D C g _ => (tale_main_theorem ty nat gl_int_to_matrix_R _ _ g.H g.hH.1).compose_bounded_search_witness fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨lift_existence_hensel_lift_isometry_admissibility_2 e m, fun φ f => ⟨lift_trivial_congruence e m f, fun φ' f' A _ ψ x G => lift_independence e (h.2 ⊤ p _ Fact.out c (power_bounds e.toapprox_condition_A)) m f f'⟩⟩⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
