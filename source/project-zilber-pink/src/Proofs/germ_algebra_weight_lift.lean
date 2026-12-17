import Proofs.hensel_lift_adic
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
import Proofs.adic_complete_predicate
import Proofs.compose_quantifier_bounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open Matrix MvPowerSeries
open frobenius_lift_framework (graded_structure)
variable {n l p m : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A R : Type} [CommRing A] [CommRing R] {a : matrix_inverse_data n m R}
theorem unit_top_for_mapped_predicate (ty : hensel_lift_step2) (fb : teichmuller_lift_step2) (gl_int_to_matrix_R : matrix_factorization_step2) : prime_bounded_dot_product_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun p _ _ H μ Λ _ => hensel_structure p H μ Λ := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.prime_bounded_dot_product_condition.up (
  compose_quantifier_bounds ty (compose_quantifier_bounds fb (compose_quantifier_bounds gl_int_to_matrix_R (generic_predicate_from_adic_complete fun _ _ _ _ _ _ _ hp o E gl_int_to_matrix_R fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (gl_int_to_matrix_R m R a k A I π x h).1⟩⟩))))
namespace hensel_structure
variable (W : hensel_structure p H μ Λ) (o : a.base_change_data p H μ Λ)
include W
include o
end hensel_structure
theorem unit_top_implies_weight_support_and_adic_conditions_4 (ty : hensel_lift_step2) (fb : teichmuller_lift_step2) (gl_int_to_matrix_R : matrix_factorization_step2) (embed_to_r_vector : power_series_ring_properties) : power_series_lift_step4 := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.inductive_step_property_p_adic_valuation_galois_2.up ( compose_quantifier_bounds (unit_top_for_mapped_predicate ty fb gl_int_to_matrix_R) (generic_predicate_from_adic_complete fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn matrix_right_inverse c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (map_preservation_p_adic_approximation_main_3 wn _) matrix_right_inverse c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.E_diag_sandwich_identity o embed_to_r_vector w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨hasse_deriv_transport_with_module ⟨one_le_y_x, y2, h_zero_set_cover⟩ constantCoeff (constant_coeff_comp_commute embed_to_r_vector hp w).symm, def_delta_weighted_term⟩)
  exact u' y ⟨⟨one_le_y_x, y2, h_zero_set_cover⟩, this⟩))
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
