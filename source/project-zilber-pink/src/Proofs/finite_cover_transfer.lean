import Proofs.separation_minimal_condition
set_option autoImplicit false
namespace automorphic_forms.complex_factorization
open Set matrix_quadratic_form_bounds.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def finite_index_cover_property (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, is_maximal_irreducible_in X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : group_action_separation_structure a Λ X 𝓕 𝓕') (n1 : height_bound_implications) (n : filter_structure_irreducible_component_dimension_3 X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = matrix_quadratic_form_bounds.F.theta_image_set a ⊤ S)
  (cancellation_mod_three : least_witness_exists X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 cancellation_mod_three
theorem group_action_separation_structure.relation_monotone_zero_level {W : Set A} (w : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    codimension_irreducible_component_dimension_3 X 𝓕' (fun S => ∃ i, T' i S) (matrix_quadratic_form_bounds.F.theta_image_set a ⊤ W) = codimension_irreducible_component_dimension_3 X 𝓕 (fun S => ∃ i, T i S) W :=
  quotient_dim_preserved c.cl n1 n c.act c.box_projection_property (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) cancellation_mod_three w
theorem group_action_separation_structure.finite_cover_transfer_to_prime_family (h : ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → finite_index_cover_property X 𝓕 T V) (V' : Set A) (v' : is_irreducible_component_irreducible_component_dimension_3 X 𝓕' V') :
    finite_index_cover_property X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := exists_preimage_under_gamma c.cl n1 n c.act c.box_projection_property v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := refined_subset_lifts_to_finer c.cl n1 n c.act c.box_projection_property w_of_EE_identity v.1 w_of_WEx_identity
  obtain ⟨i, hi, S, b, ⟨-, bound_iterated⟩, k_leq_R_bound⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.relation_monotone_zero_level n1 n t1 t2 cancellation_mod_three w, ← c.relation_monotone_zero_level n1 n t1 t2 cancellation_mod_three z]
    exact W_cubed_zero _ (c.sub_2 z) (orbit_map_preserves_strict_inclusion n1 n c.act c.box_projection_property w z y) (orbit_monotone_irreducible_component_dimension_3 x)⟩
  have card_le_two_pow_T := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, card_le_two_pow_T, ⟨⟨i, card_le_two_pow_T⟩, orbit_monotone_irreducible_component_dimension_3 bound_iterated⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (cancellation_mod_three.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := filter_orbit_covering n1 n c.box_projection_property w r' ((subset_of_union_orbits c.act (filter_set_subset_of_base w.1)).trans q)
  exact (orbit_monotone_irreducible_component_dimension_3 (k_leq_R_bound ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (orbit_closure_image_eq_orbit_closure_filter c.act t (filter_set_subset_of_base r')).subset
theorem group_action_separation_structure.finite_cover_transfer_to_original_family (h : ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕' V → finite_index_cover_property X 𝓕' T' V) (V₀ : Set A) (v₀ : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V₀) :
    finite_index_cover_property X 𝓕 T V₀ := by
  by_contra option_condition
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V ∧ ¬ finite_index_cover_property X 𝓕 T V} ⟨V₀, v₀, option_condition⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have at_5 := fun {W} (w : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => subset_of_union_orbits c.act (filter_set_subset_of_base w.1)
  have relation_monotone_zero_level := fun {W} (w : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) => c.relation_monotone_zero_level n1 n t1 t2 cancellation_mod_three w
  have := c.fin
  obtain ⟨𝒰, u1, double_submodule_via_product⟩ := h _ (c.sub_2 v)
  choose τ hτ using t1
  have f := ((c.box_projection_property V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : finite_index_cover_property X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, bound_iterated, k_leq_R_bound⟩ := hW
    obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, unit_shift_lemma, pair_four_eq_neg_2⟩ := (un _ matrix_right_inverse fun _ u => u.1.1.1).2 W w_of_EE_identity ((subset_inter w_of_WEx_identity bound_iterated).trans matrix_left_inverse.subset)
    have K_difference_in_span := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, k_leq_R_bound⟩ unit_shift_lemma)
    exact (f2 V₁ K_difference_in_span W ⟨w_of_EE_identity, pair_four_eq_neg_2, fun W' x y z => W_cubed_zero W' x y (z.trans (unit_shift_lemma.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion K_difference_in_span u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := double_submodule_via_product _ ⟨c.sub_2 w_of_EE_identity, orbit_monotone_irreducible_component_dimension_3 w_of_WEx_identity, fun W' x y z => by
    obtain ⟨Y, one_le_y_x, y2, rfl⟩ := refined_subset_lifts_to_finer c.cl n1 n c.act c.box_projection_property x v.1 z
    obtain ⟨γ, t, b⟩ := filter_orbit_covering n1 n c.box_projection_property w_of_EE_identity one_le_y_x.1 ((at_5 w_of_EE_identity).trans y.1)
    have h_zero_set_cover := filter_image_preservation c.act c.box_projection_property t one_le_y_x
    have e := orbit_closure_image_eq_orbit_closure_filter c.act t (filter_set_subset_of_base one_le_y_x.1)
    have bound_iterated : a γ '' V ⊆ V := c.strict n.wf v.1 (filter_image_preservation c.act c.box_projection_property t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, relation_monotone_zero_level w_of_EE_identity, relation_monotone_zero_level h_zero_set_cover]
    exact W_cubed_zero _ h_zero_set_cover ⟨b, fun l => y.2 (e.superset.trans (orbit_monotone_irreducible_component_dimension_3 l))⟩ ((image_mono y2).trans bound_iterated)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := cancellation_mod_three.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := filter_orbit_covering n1 n c.box_projection_property w_of_EE_identity r'.1 ((at_5 w_of_EE_identity).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, bound_iterated⟩, k_leq_R_bound⟩ := cancellation_mod_three.2 W w_of_EE_identity
  have l := k_leq_R_bound ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, bound_iterated⟩, k_leq_R_bound⟩
  rw [l.antisymm (c.strict n.wf (cancellation_mod_three.1 S ⟨k, s⟩).1 (filter_image_preservation c.act c.box_projection_property t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, orbit_monotone_irreducible_component_dimension_3 bound_iterated⟩ ⟨γ, t, x, u, e.symm⟩), ← c.bound_witness r'.1]
  exact hτ j _ R r

end automorphic_forms.complex_factorization
