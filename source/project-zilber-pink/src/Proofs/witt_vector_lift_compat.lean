import Proofs.hensel_lifting_structure
import Proofs.bounded_field_degree_2
import Proofs.lifting_approximation_properties
import Proofs.hensel_teichmuller_lifting
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.weight_decomposition_data (padic_data_structure lift_condition_for_members lift_ideal_map flat_mul_right lift_ring_homomorphism_compat span_t_le_R_one prime_span_self_condition derivative_transition_matrix frame_structure_pade_approximation_main eq_zero_of_mem_all_powers)
open frobenius_lift_framework (graded_structure)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : sq_matrix n A}
  {Z Z' : vec_2 n A}
theorem tale_main_theorem (s : algebraic_group_decomposition.Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → hensel_lift_structure p H μ := by
  obtain ⟨c, c0, h⟩ := adic_completeness_from_prime_bound s
  obtain ⟨c1, -, h1⟩ := almost_complex_lattice_automorphic.weight_decomposition_data.teichmuller_lifting_step_two _ _ H s
  obtain ⟨c2, -, h2⟩ := almost_complex_lattice_automorphic.weight_decomposition_data.matrix_factorization_step_two _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P p_lifts_to_ring f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P p_lifts_to_ring).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (prime_span_self_condition hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have scaled_matrix_entry_expansion : IsUnit (2 * 3 : A) := by convert E.scaled_matrix_entry_expansion using 1; norm_num
  have γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A := ⟨isUnit_of_mul_isUnit_left scaled_matrix_entry_expansion, isUnit_of_mul_isUnit_right scaled_matrix_entry_expansion, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.uniform_ball i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from algebraic_group_decomposition.ad_single_basis_image i] at this
    rw [algebraic_group_decomposition.ad_single_basis_image]; exact this⟩
  obtain ⟨g', -, e⟩ := algebraic_group_decomposition.differential_order.G_has_inverses γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), algebraic_group_decomposition.differential_order.group_elements_satisfy_homogeneous_degree_bound γ h⟩, fun i j z => by_contra fun c =>
    z (algebraic_group_decomposition.differential_order.G_subset h i j c)⟩
theorem induction_on_Q {Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop}
    (h : ∀ p n l (H : graded_structure n l) μ Λ c, hensel_lift_structure p H μ → Q p H μ Λ c) : prime_bounded_dot_product_condition (term_lkhxgh := (Nat.mul 30 (fast_growing_bounds_algebraic.Y.tower_10_pow_100 4))) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) Q :=
  fun n l H s => (tale_main_theorem s).compose_bounded_search_witness fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace hensel_lift_structure
variable (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ Λ) (P : p_adic_complete_regular p A)
include K ok P
end hensel_lift_structure
theorem compatibility_of_lifts_under_morphism_witt_vector_factorization : compatibility_of_lifts_under_morphism_pade_approximation_main := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.inductive_step_property_p_adic_valuation_galois_2.up ( induction_on_Q fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_out_component fl f c _ _ _ _ P _ => K.functoriality_of_witt_lift ok P h_out_component fl f c)
end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
