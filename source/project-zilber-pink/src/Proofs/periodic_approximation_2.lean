import Proofs.diophantine_approximation_property
import Proofs.periodic_approximation
import Proofs.poly_growth_integrality
import Proofs.iterated_tower_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.sl2_triple_quadratic_forms
open almost_complex_lattice_automorphic

theorem predicate_invariant_under_lift (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (a : field_jacobian_criterion_main) (b : iterative_sequence_structure) : periodic_approximation_property :=
    fun n L J M s m submatrix_2 M0 block_matrix_type l r θ ζ monomial_to_poly => by
  have h_exists_13 := F.iterated_tower_bounds.monotone_iterated_tower_bounds_2 monomial_to_poly (s_leq_bound_function s)
  have e : subgroup_congruence_condition L J θ M fun ω => entropy_bound_function (ω + s) := fun Γ u v S => by
    have k : ∀ W, S = jet_universe_contains_special_set Γ W → jet_universe_contains_special_set (tag_of L J M) S = S := by
      rintro W rfl
      exact good_tuple_structure_polynomial_representation_and_determinant_solvers.closure_eq_invariant_set.2 fun γ h => good_tuple_structure_polynomial_representation_and_determinant_solvers.closure_eq_invariant_set.1 (good_tuple_structure_polynomial_representation_and_determinant_solvers.hull_idempotent_subset (D := ⟨n, L, J, m⟩) le_rfl W) γ (u h)
    obtain ⟨p, q⟩ := (b n L J M s m submatrix_2 M0 block_matrix_type l r θ ζ monomial_to_poly).2 Γ (Q.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (D := ⟨n, L, J, m⟩) lv M0 u v) S
    exact ⟨fun ω c => c.elim fun _ z => Eq.subst (motive := polynomially_definable_set L J θ _) (k _ z.2.2) (p ω c), fun V W o c => c.1.1.elim fun _ z =>
      Eq.subst (motive := fun Z => supported_on_finset L J Γ W (V ∩ Z)) (k _ z.2.2) (q V W o c)⟩
  exact ⟨a n L J M s m submatrix_2 M0 block_matrix_type l r θ ζ monomial_to_poly, e, Q.H.height_one_spectrum_of_maximal (D := ⟨n, L, J, m⟩) lv fr ho theta_specialization subgroup_finiteness_property_base n1 submatrix_2.1 M0 h_exists_13 (a n L J M (entropy_bound_function s) m
    ⟨submatrix_2.1.trans (s_leq_bound_function s), fun i j k => (submatrix_2.2 i j k).trans (by exact_mod_cast s_leq_bound_function s)⟩ M0 block_matrix_type (l.trans (s_leq_bound_function s)) r θ ζ h_exists_13) e⟩
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.sl2_triple_quadratic_forms
