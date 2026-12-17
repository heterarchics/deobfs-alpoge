import Proofs.automorphic_form_covering
import Proofs.annihilator_submodule
import Proofs.subspace_rational_lift

set_option autoImplicit false
namespace automorphic_transfer_framework.Sc
open almost_complex_lattice_automorphic automorphic_transfer_framework.analytic_path_structure automorphic_transfer_framework.analytic_coordinate_subalgebra Set
theorem closure_under_relation_from_many_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (map_to_V : combined_structural_conditions_analytic_coordinate_subalgebra) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) (property_N : structural_axioms) (gp : ring_structure_axiom)
    (bounded_of_succ : nullstellensatz_closure) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) (embed_to_r_vector : separation_and_eigenvalue_conditions) (em : embedding_existence_automorphic_transfer_framework) : closure_under_relation := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, fiber_norm_scaling, -, embed_torsion⟩ := boolean_formula.main_existence_proved_annihilator_submodule_functional a n D μ₀ h₀ g r B 𝔲 e U μ m u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero
  refine equivalence_property_under_conditions a y map_to_V d t lc weighted_matrix_sum al property_N gp bounded_of_succ fx im embed_to_r_vector h₀ e fiber_norm_scaling (fun _ u => u.1) embed_torsion ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((property_N n D μ₀ h₀).2.1 p v.1).1 s (u_in u), ?_⟩) ar
  rw [ring_hom_commutes.transpose_2 v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono double_submodule_via_product) u)
end automorphic_transfer_framework.Sc
