import Proofs.zero_set_decomposition
import Proofs.quotient_orbit_existence

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Set matrix_quadratic_form_bounds.F automorphic_forms.complex_factorization automorphic_torus_weight

theorem conditional_group_action_transfer_unconditional : height_submodule_implies_group_action_transfer := fun n1 A G _ a Λ X 𝓕 𝓕' is_toric_image_set nullstellensatz_hyp c n s1 s2 cancellation_mod_three => by
  have relation_monotone_zero_level := fun {W} (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => quotient_dim_preserved c.cl n1 n c.act c.box_projection_property (fun S u γ _ => s1 S u γ) s2 cancellation_mod_three w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      idx_2 a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [idx_2, biInter_empty, inter_univ]
    | insert _ _ ih => rw [idx_2, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have at_5 := fun {W} (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => subset_of_union_orbits c.act (filter_set_subset_of_base w.1)
  refine ⟨fun V W => bounded_of_succ c n1 n relation_monotone_zero_level, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n relation_monotone_zero_level (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (at_5 w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((at_5 y.1).trans (h.2 ⟨c.sub_2 y.1, (orbit_monotone_irreducible_component_dimension_3 y.2).trans ((c.cl Z).1 z).2.subset⟩ (orbit_monotone_irreducible_component_dimension_3 l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ drop_prefix_x a Z q}, ⟨c.sub_2 h.1.1, orbit_monotone_irreducible_component_dimension_3 (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, one_le_y_x, y2, rfl⟩ := refined_subset_lifts_to_finer c.cl n1 n c.act c.box_projection_property y.1
    (m {V | matrix_quadratic_form_bounds.F.ring_like_structure_on_relation X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := filter_orbit_covering n1 n c.box_projection_property h.1.1 one_le_y_x.1 ((at_5 h.1.1).trans l)
  exact (orbit_closure_image_eq_orbit_closure_filter c.act t (filter_set_subset_of_base one_le_y_x.1)).superset.trans
    (orbit_monotone_irreducible_component_dimension_3 (h.2 ⟨filter_image_preservation c.act c.box_projection_property t one_le_y_x, conjugate_sandwich_eq_id c z h.1.2 b y2⟩ b))

end almost_complex_lattice_automorphic.derivation_basis_structure
