import Proofs.quadratic_form_bounded_approx
import Proofs.subgroup_span_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.dependence_transfer
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers

theorem subgroup_finiteness_property_base (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (shift_two : matrix_quadratic_form_bounds.F.range_el_three_inr) (rational_units_to_U_map : matrix_quadratic_form_bounds.F.group_action_dimension_transfer_irreducible_component_dimension_3) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (p2 : matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance)
    (al : almost_complex_lattice_automorphic.master_axioms) (main_bounded_result : approximate_eigenvector_condition) (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (theta_specialization : analytic_torsor_property) (sp : tate_curve_property) (mul_e2_eq_self : almost_complex_lattice_automorphic.divisibility_base_property) : efficient_domain_existence := fun D Γ ar => by
  have s := (approx_star n1 shift_two rational_units_to_U_map proj_second_component p2 lv le_H_plus_one_times_pi action_preserves_subspace_and_rank al main_bounded_result fintype_index ho embed_to_r_vector theta_specialization sp).1 mul_e2_eq_self D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := mul_e2_eq_self D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := normal_basis_exists n1 proj_second_component p2 lv main_bounded_result fintype_index ho embed_to_r_vector theta_specialization sp B ar
  have c : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, multiplicative_action_instance γ x ∈ W := fun W => by
    rw [k.c'.cl, group_span_via_action, closure_eq_invariant_set]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold almost_complex_lattice_automorphic.irreducible_chain_indices almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3 at b
  rw [k.e] at b
  exact b

end fast_growing_bounds_algebraic.B.dependence_transfer
