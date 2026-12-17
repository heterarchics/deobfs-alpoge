module
public import Proofs.ramification_galois_descent
public import Proofs.homogeneous_specialization_cover
public import Proofs.algebraic_retraction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial gluing_data_structure_derivation_height_main

theorem divisibility_closure_existence : divisibility_closure_condition := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, total_degree_le_n, hd⟩ :=
    divisibility_closure_condition.exists_bounded_transcendence_degree S (H : Set (S.G.pointed_stalk_hom S.E)) H.zero_mem
  have kernel_nonzero : (S.frobenius_twisted_vector W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.vanishing_condition_transcendence_setup (S.frobenius_twisted_vector W) W := (number_field_setup.specialization_equivalence.equivalence_iff S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.kernel_eq_image_pi_smul (pointed_stalk_hom.representative_satisfies_representative_relation W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := kernel_nonzero
  have h_p0_in_h : p₀ ∈ H := divisibility_closure_condition.membership_transfer_via_span S hH hW hp₀
  set Z := W + S.const L (-p₀) with z_def_3
  have morphism_evaluation_at_points : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) Z := divisibility_closure_condition.add_const_preserves_relation S H hW (H.neg_mem h_p0_in_h)
  have h0 : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector Z := by
    have h := number_field_setup.specialization_equivalence.congruence_add_const S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.map_scalar_tower_self_is_id S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous Z
  have h_d_exists : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, h_b_elem, boolean_component_weight⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (-W)
    have e1 := def_main_prop_8.trdeg_bound_from_difference_kernel (E := S.E) S.G S.homogeneous boolean_component_weight 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).compatibility_condition_extension_data_boundedness v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [z_def_3]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact boolean_component_weight
    exact total_degree_le_n.trans (e1.trans (def_main_prop_8.trdeg_bound_from_difference_kernel (E := S.E) S.G S.homogeneous hy' (-p₀) hv' h_b_elem.2.1))
  have hsub : ∀ z ∈ S.frobenius_twisted_vector Z, ∀ w ∈ S.frobenius_twisted_vector Z, ∀ c ∈ S.frobenius_twisted_vector Z, z + w - c ∈ S.frobenius_twisted_vector Z := fun z hz w hw c hc =>
    divisibility_closure_condition.additive_combination_in_span S H hH hd morphism_evaluation_at_points hy' hb' h_d_exists morphism_evaluation_at_points hz hw hc
  let H₀ : AddSubgroup (S.G.pointed_stalk_hom S.E) :=
    { carrier := S.frobenius_twisted_vector Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have h_mem_ideal : S.frobenius_twisted_vector Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, is_unit_preserved_under_ring_map⟩ := number_field_setup.specialization_equivalence.exists_base_change_polynomial S Z
  refine ⟨H₀, fun p hp => divisibility_closure_condition.membership_transfer_via_span S hH morphism_evaluation_at_points hp, ?_,
    divisibility_closure_condition.trdeg_bound_from_subgroup_data S H hH hd morphism_evaluation_at_points hy' hb' h_d_exists H₀ h_mem_ideal, K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := divisibility_closure_condition.surjective_onto_interval S (H : Set (S.G.pointed_stalk_hom S.E))
    have h_charpoly_eval : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_field_exists⟩ := hC j
      exact divisibility_closure_condition.membership_transfer_via_span S hH hη (h_field_exists ▸ hc)
    have h_param_20 : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, h_field_exists⟩ := hC j
      rw [h_field_exists] at hw hc
      have := divisibility_closure_condition.additive_combination_in_span S H hH hd morphism_evaluation_at_points hy' hb' h_d_exists hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, h_charpoly_eval j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have kernel_nonzero : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos kernel_nonzero]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := h_param_20 j p hj kernel_nonzero.some kernel_nonzero.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← number_field_setup.specialization_equivalence.degree_invariant_under_map S K₀.val P₀, is_unit_preserved_under_ring_map]; exact h_mem_ideal

end valuation_height_bounds_4.derivation_height_main
