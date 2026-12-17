import Proofs.bounded_system_complexity
import Proofs.lattice_closure_extension
import Proofs.span_invariants_embedding_2

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.truncation_cone_approximation
open almost_complex_lattice_automorphic automorphic_transfer_framework Set
open automorphic_forms.complex_factorization (filter_set_subset_of_base dim_gamma_image_equals_dim dim_invariant_under_gamma_closure star_filter_monotone exists_preimage_under_gamma)

theorem theta_image_set (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (mul_e2_eq_self : divisibility_base_property) (l1 : dimension_and_lattice_properties) (emb : embedding_existence_automorphic_transfer_framework) (h_dim_eval : weight_inclusion) (local_analytic_chart_existence_holds : local_analytic_chart_existence_automorphic_transfer_framework) (aut : automorphic_transfer_framework.structural_axioms) (embed_to_r_vector : separation_and_eigenvalue_conditions) (grp : ring_structure_axiom)
    (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion) (weight_ker_subgroup : gamma_function_space_inclusion) (main_existence_with_rank : gamma_space_is_eigenspace) (mod : property_existence_and_separation) (alg : property_dimension_bound) (weighted_matrix_sum : rank_comparison_and_fiber_condition) : localization_property := fun n D μ₀ p Γ C a' h V v => by
  have c := analytic_path_structure.cast_to_complex local_analytic_chart_existence_holds aut p
  have n1 := a.G.f.height_bound_implies_2
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := dimension_shift_under_extension a from_a mul_e2_eq_self l1 emb h_dim_eval embed_to_r_vector grp measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup mod alg weighted_matrix_sum p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union aut embed_to_r_vector p a₀ b (l.trans inf_le_right) nm
  have c₁' := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union aut embed_to_r_vector p a' b (l.trans inf_le_left) nm
  have c₀ := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union (D := D.bot_2) aut embed_to_r_vector p a₀ b (l.trans inf_le_right) nm
  have c_prime := good_tuple_structure_polynomial_representation_and_determinant_solvers.diophantine_union (D := D.bot_2) aut embed_to_r_vector p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.bdd_above_implies n₁.wf n₁.bdd
  have orthogonal_pair_l := c₀.bdd_above_implies n₀.wf n₀.bdd
  have st := c.vanishing_set_iff_equiv_invariant a'
  have subtype_injection : V ⊆ automorphic_transfer_framework.affine_set D μ₀ := filter_set_subset_of_base (𝓕 := automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
  have op : ∀ W, good_pair_relation D μ₀ Γ V W → good_pair_relation D.bot_2 μ₀ Γ V W := fun W o => order_isomorphism_preservation (X := automorphic_transfer_framework.affine_set D μ₀) (𝓕 := automorphic_transfer_framework.eval_family_on_support D.bot_2 μ₀ Γ)
    (𝓖 := automorphic_transfer_framework.eval_family_on_support D μ₀ Γ) (multiplicative_submultiplicative := automorphic_transfer_framework.schneider_transcendence_height D.bot_2 μ₀ Γ) (neighborhood_structure := automorphic_transfer_framework.schneider_transcendence_height D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => trivial_equiv c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := exists_preimage_under_gamma c₁'.cl n1 o₁ c₁'.act c₁'.box_projection_property w
      have y0_in_domain_X := trivial_equiv c b y
      exact ⟨(dim_gamma_image_equals_dim c_prime.cl n1 orthogonal_pair_l c_prime.act c_prime.box_projection_property y0_in_domain_X).trans ((dim_gamma_image_equals_dim c₀.cl n1 orthogonal_pair_l c₀.act c₀.box_projection_property y0_in_domain_X).symm.trans
        ((du _ (c₁.sub_2 y).1 (c₀.sub_2 y0_in_domain_X)).trans (congrArg (· + k) ((dim_gamma_image_equals_dim c₁.cl n1 o₁ c₁.act c₁.box_projection_property y).trans
          (dim_gamma_image_equals_dim c₁'.cl n1 o₁ c₁'.act c₁'.box_projection_property y).symm)))), orthogonal_pair_l.bdd.mono ((dim_invariant_under_gamma_closure c_prime.cl n1 orthogonal_pair_l c_prime.act c_prime.box_projection_property
            (automorphic_forms.complex_factorization.orbit_closure_idempotent_orbit_closure_filter c_prime.act (filter_set_subset_of_base y.1)).subset).subset.trans (star_filter_monotone (filter_set_subset_of_base w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, top_level_sigma_equals_base.ge (mem_connectedComponentIn p)⟩, by
      rw [top_level_sigma_equals_base, ((st (automorphic_transfer_framework.affine_set D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨integral_extension_property_analytic_subring_integrality aut p s, main_existence_with_rank _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => condition_full_equiv aut p a' s (good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_implies_stability ((st W).1 w.1).2) m (filter_set_subset_of_base w.1 m) l) v o
  refine ⟨⟨δ, (constrained_set_subset_of_Z (D := D) (μ₀ := μ₀)).antisymm (lattice_subset_implies_constrained_containment subtype_injection (good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_implies_stability v1) subset_rfl) ▸ transfer_across_D_span_invariants_and_embedding_extensions_3 c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, l_fixes_vector_c⟩ := h2 δ (vanishing_via_degree_bound t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := l_fixes_vector_c W (op W o)
  exact ⟨_, transfer_across_D_span_invariants_and_embedding_extensions_3 c integer_matrix_one, ⟨o.1, lattice_subset_implies_constrained_containment (o.2.1.trans subtype_injection) (good_tuple_structure_polynomial_representation_and_determinant_solvers.fixed_implies_stability ((st W).1 o.1.1).2) total_scale.1.2⟩,
    fun Y y l => total_scale.2 ⟨trivial_equiv c a' y.1, y.2.trans constrained_set_subset_of_Z⟩ l⟩

end diophantine_approximation_bounds_7.truncation_cone_approximation
