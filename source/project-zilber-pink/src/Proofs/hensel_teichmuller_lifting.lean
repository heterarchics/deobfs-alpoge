import Proofs.padic_lift_structure
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
import Proofs.adic_completeness
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix Filter almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
variable {n l m m' m'' p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : sq_matrix n A} {u : Fin m → A}
namespace padic_data_structure
variable (o : padic_data_structure p H Λ a)
include o
variable (hp : p.Prime) (h : subspace_data_structure p I π)
include hp h
variable (product_height : cell_lifting_data (.span {π}) x x')
include product_height
variable (t : weight_decomposition_data H a I x x' Y)
include t
end padic_data_structure
theorem hensel_lifting_step_two : hensel_lift_step2 := fun _ _ H s => (adic_completeness_from_prime_bound s).compose_bounded_search_witness fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h product_height => by
  have o := lift_condition_for_members ok
  refine ⟨o.unique_transition_matrix hp h product_height, fun Y t => ?_⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := o.implies_conditions hp h product_height t
  have := h.2.2.1
  exact ⟨bound_iterated, fun i j => Ideal.mem_span_singleton.2 (k_leq_R_bound i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).regular_p_divisibility_factorization h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) bound_iterated (low (e ▸ k_leq_R_bound)), fun _ _ => o.transition_matrix_transitivity hp h product_height t⟩⟩
theorem hensel_lifting_step_one : hensel_lift_step1 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_out_component fl _ _ _ _ _ _ h product_height t =>
  (lift_condition_for_members ok).transition_matrix_ring_homomorphism_compat hp h product_height t (lift_condition_for_members h_out_component) fl⟩
theorem teichmuller_lifting_step_two : teichmuller_lift_step2 := fun _ _ H s => (adic_completeness_from_prime_bound s).compose_bounded_search_witness fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa p_lifts_to_ring => by
  have o := lift_condition_for_members ok
  have h := prime_span_self_condition hp (by have := (g.2 p μ hp l w).1; omega) pa
  have product_height := fun x : R →+* A => lift_ring_homomorphism_compat (x := x) p_lifts_to_ring ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.unique_transition_matrix hp h (product_height x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := o.implies_conditions hp h (product_height x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).regular_p_divisibility_factorization h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) bound_iterated (low k_leq_R_bound)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ok.wn
  refine ⟨⟨_, bounded_mul_F c1 (map_weight_support_and_adic_conditions_3 matrix_right_inverse x), by rw [matrix_left_inverse, Matrix.map_mul, map_weight_support_and_adic_conditions_4, ← mul_assoc, c2, mul_assoc]⟩, fun d => flat_mul_right
    (o.flat_map_eq h.2.2.2.1 (derivative_transition_matrix ok) d) (o.derivation_transition_matrix hp h (product_height x) t (d.map_natCast p) (derivation_preserves_span_powers d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have double_poly_map : cell_lifting_data _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.unique_transition_matrix hp h double_poly_map
  have z' := lift_ideal_map φ (span_t_le_R_one φ) z
  have t₃ := o.transition_matrix_transitivity hp h double_poly_map t₂ (product_height x') t₁
  rw [commutes_with_all_tovs, mul_assoc, ← o.transition_matrix_ring_homomorphism_compat hp h z.1 z o (derivative_transition_matrix ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.unique_transition_matrix hp h t₃.1).unique t₃ (o.transition_matrix_transitivity hp h (product_height x) t z'.1 z')]⟩
theorem matrix_factorization_step_two : matrix_factorization_step2 := fun _ _ H s => (adic_completeness_from_prime_bound s).compose_bounded_search_witness fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.global_lift_condition.elim fun e he => (lift_condition_for_members ok).action_identity_compat hp h G e he x, fun _ => G.unique_Z_mod_pi_exists h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end almost_complex_lattice_automorphic.weight_decomposition_data
