import Proofs.cocycle_weight_differences

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

section
variable {d : ℕ} {V : Type}

private theorem gen_is_involution_order_weight_and_properties (i : Fin d) : gen i * gen i = (1 : Order.involution_group d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem gen_inverse_eq_gen (i : Fin d) : (gen i)⁻¹ = (gen i : Order.involution_group d) :=
  inv_eq_of_mul_eq_one_right (gen_is_involution_order_weight_and_properties i)

private theorem diag_sym2_action_fixes [DecidableEq V] {e : Sym2 V} (he : e.IsDiag) (w : V) : rmk_dual e w = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [group_cocycle_and_valuation_axioms.rmk_dual]

private theorem diag_sym2_elements_equal {e : Sym2 V} (he : e.IsDiag) {u w : V} (hu : u ∈ e) (hw : w ∈ e) :
    u = w := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    rw [Sym2.mem_iff, or_self] at hu hw
    rw [hu, hw]

private theorem mem_cocycle_weight_difference_2 (S : Finset (Fin d)) : involution_of_finset S ∈ sub_2 S := by
  unfold involution_of_finset product_eval
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

variable [DecidableEq V] [Fintype V] (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem action_mul_compat_cocycle_weight_difference_3 (v : V) (g h : Order.involution_group (d + 2)) : transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem cocycle_identity_cocycle_weight_difference_2 (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem action_identity_left (v : V) : transport_vertex ε v 1 = v := (hW d V ε v).2.1

private theorem cocycle_identity_cocycle_weight_difference_3 (v : V) : minimal_poly_product ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem action_gen_eq_sym2_action (v : V) (i : Fin (d + 2)) : transport_vertex ε v (gen i) = group_cocycle_and_valuation_axioms.rmk_dual (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem cocycle_gen_conditional (v : V) (i : Fin (d + 2)) :
    minimal_poly_product ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private theorem action_cocycle_retraction (v : V) (g : Order.involution_group (d + 2)) : transport_vertex ε v (minimal_poly_product ε v g) = transport_vertex ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem cocycle_determined_by_action (hS : fixed_point_triviality) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, ring_like_structure_on_relation ε T v) (w : V) {g g' : Order.involution_group (d + 2)} (hg : g ∈ sub_2 T) (hg' : g' ∈ sub_2 T)
    (h : transport_vertex ε w g = transport_vertex ε w g') : minimal_poly_product ε w g = minimal_poly_product ε w g' := by
  have H_product_rule : g' = g * (g⁻¹ * g') := by group
  have multi_index_state_construction : transport_vertex ε (transport_vertex ε w g) (g⁻¹ * g') = transport_vertex ε w g := by
    rw [← action_mul_compat_cocycle_weight_difference_3 hW, ← H_product_rule, h]
  have house_one_le_one_house_function_and_theta_polynomials := hS d V ε T (transport_vertex ε w g) hε (hT _) (g⁻¹ * g') (mul_mem (inv_mem hg) hg') multi_index_state_construction
  rw [H_product_rule, cocycle_identity_cocycle_weight_difference_2 hW, house_one_le_one_house_function_and_theta_polynomials, mul_one]

private theorem cocycle_image_finite (hS : fixed_point_triviality) (hε : ∀ i, ¬(ε i).IsDiag) {T : Finset (Fin (d + 2))}
    (hT : ∀ v, ring_like_structure_on_relation ε T v) (w : V) : ((fun g => minimal_poly_product ε w g) '' (sub_2 T : Set (Order.involution_group (d + 2)))).Finite := by
  apply Set.Finite.of_finite_image (f := transport_vertex ε w) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ h
  simp only [action_cocycle_retraction hW] at h
  exact cocycle_determined_by_action hW ε hS hε hT w hg hg' h

end

theorem separation_preservation_from_hypotheses : hypothesis_bundle_implies_separation_preservation := by
  intro feasible_set_def erase hypothesis_implies_triviality
  unfold separation_preservation induction_scheme_resolution_approximation_system
  intro d D V _ _ j ε ε' group_morphism_eq_of_hom_eq S hclosed h_iterate_succ v
  have hW := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  set T : Finset (Fin (d + 2)) := {i | j i ∈ S} with ht_def
  have hε : ∀ i, ¬(ε i).IsDiag := fun i => (group_morphism_eq_of_hom_eq.1 i).2
  obtain ⟨π, σ, hgen, -, -, h_result_9⟩ := erase d D V j ε ε' group_morphism_eq_of_hom_eq
  have h_sigma_in_s : ∀ g ∈ sub_2 T, σ g ∈ sub_2 S := by
    intro g hg
    refine (Subgroup.closure_le ((sub_2 S).comap σ)).2 ?_ hg
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, ht_def] at hi
    simp only [SetLike.mem_coe, Subgroup.mem_comap, (hgen i).2]
    exact Subgroup.subset_closure ⟨j i, hi, rfl⟩
  let Inv : Order.involution_group (D + 2) → Prop := fun h =>
    (∃ g ∈ sub_2 T, transport_vertex ε v g = transport_vertex ε' v h ∧ minimal_poly_product ε' v h = σ (minimal_poly_product ε v g)) ∨
    ∃ p ∈ S, p ∉ Set.range j ∧ ∃ u ∈ ε' p, ∃ g ∈ sub_2 T, transport_vertex ε v g = u ∧ ∃ g' ∈ sub_2 T,
      transport_vertex ε u g' = transport_vertex ε' v h ∧ minimal_poly_product ε' v h = σ (minimal_poly_product ε v g) * gen p * σ (minimal_poly_product ε u g')
  have step : ∀ h, Inv h → ∀ i ∈ S, Inv (h * gen i) := by
    intro h hh i hi
    have hdm := action_mul_compat_cocycle_weight_difference_3 hW ε' v h (gen i)
    have hlm := cocycle_identity_cocycle_weight_difference_2 hW ε' v h (gen i)
    by_cases hr : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hr
      have hk : gen k ∈ sub_2 T := Subgroup.subset_closure ⟨k, by simpa [ht_def] using hi, rfl⟩
      have moller_column_decomposition : transport_vertex ε' (transport_vertex ε' v h) (gen (j k)) = transport_vertex ε (transport_vertex ε' v h) (gen k) := by
        rw [← (hgen k).2]; exact ((h_result_9 _).2 _).1
      have l_ne_one : minimal_poly_product ε' (transport_vertex ε' v h) (gen (j k)) = σ (minimal_poly_product ε (transport_vertex ε' v h) (gen k)) := by
        rw [← (hgen k).2]; exact ((h_result_9 _).2 _).2
      rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g, hg, hgu, g', hg', hd, hx⟩
      · refine Or.inl ⟨g * gen k, mul_mem hg hk, ?_, ?_⟩
        · rw [action_mul_compat_cocycle_weight_difference_3 hW, hdm, moller_column_decomposition, hd]
        · rw [hlm, l_ne_one, cocycle_identity_cocycle_weight_difference_2 hW, map_mul, hx, hd]
      · refine Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g' * gen k, mul_mem hg' hk, ?_, ?_⟩
        · rw [action_mul_compat_cocycle_weight_difference_3 hW, hdm, moller_column_decomposition, hd]
        · rw [hlm, l_ne_one, cocycle_identity_cocycle_weight_difference_2 hW, map_mul, hx, hd]
          simp only [mul_assoc]
    · have hdiag := group_morphism_eq_of_hom_eq.2 i hr
      have moller_column_decomposition : transport_vertex ε' (transport_vertex ε' v h) (gen i) = transport_vertex ε' v h := by
        rw [action_gen_eq_sym2_action hW, diag_sym2_action_fixes hdiag]
      by_cases hm : transport_vertex ε' v h ∈ ε' i
      · have l_ne_one : minimal_poly_product ε' (transport_vertex ε' v h) (gen i) = gen i := by simp [cocycle_gen_conditional hW, hm]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu, g,           hg, hgu, g', hg', hd, hx⟩
        · refine Or.inr ⟨i, hi, hr, transport_vertex ε' v h, hm, g, hg, hd,        1, one_mem _, ?_, ?_⟩
          · rw [action_identity_left hW, hdm, moller_column_decomposition]
          · rw [hlm, l_ne_one, hx, cocycle_identity_cocycle_weight_difference_3 hW, map_one, mul_one]
        · have hpi : p = i := h_iterate_succ p hp i hi hpr hr u hu (σ g')        (h_sigma_in_s g' hg')
            (by rw [((h_result_9 u).2 g').1, hd]; exact hm)
          subst hpi
          have hud : u = transport_vertex ε' v h := diag_sym2_elements_equal hdiag                  hu hm
          have house_one_le_one_house_function_and_theta_polynomials : minimal_poly_product ε u g' = 1 := hypothesis_implies_triviality d V ε T u hε (hclosed u) g' hg' (by rw [hd, hud])
          refine Or.inl ⟨g, hg, ?_, ?_⟩
          · rw [hgu, hdm, moller_column_decomposition, hud]
          · rw [hlm, l_ne_one, hx, house_one_le_one_house_function_and_theta_polynomials, map_one, mul_one, mul_assoc,   gen_is_involution_order_weight_and_properties, mul_one]
      · have l_ne_one : minimal_poly_product ε' (transport_vertex ε' v h) (gen i) = 1 := by simp [cocycle_gen_conditional hW, hm]
        have he : minimal_poly_product ε' v (h * gen i) = minimal_poly_product ε' v h := by rw  [hlm, l_ne_one, mul_one]
        have hd' : transport_vertex ε' v (h * gen i) = transport_vertex ε' v h := by    rw [hdm, moller_column_decomposition]
        rcases hh with ⟨g, hg, hd, hx⟩ | ⟨p, hp, hpr, u, hu,          g, hg, hgu, g', hg', hd, hx⟩
        · exact Or.inl ⟨g, hg, by rw [hd', hd], by rw [he,            hx]⟩
        · exact Or.inr ⟨p, hp, hpr, u, hu, g, hg, hgu, g',            hg', by rw [hd', hd], by rw [he, hx]⟩
  have hinv : ∀ h ∈ sub_2 S, Inv h := by
    intro h hh
    refine Subgroup.closure_induction_right (p := fun h _ => Inv h) ?_ ?_ ?_ hh
    · exact Or.inl ⟨1, one_mem _, by rw [action_identity_left hW, action_identity_left hW],
        by rw [cocycle_identity_cocycle_weight_difference_3 hW, cocycle_identity_cocycle_weight_difference_3 hW, map_one]⟩
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      exact step x hx i hi
    · rintro x - _ ⟨i, hi, rfl⟩ hx
      rw [gen_inverse_eq_gen]
      exact step x hx i hi
  have hF : (σ '' ((fun g => minimal_poly_product ε v g) '' (sub_2 T : Set (Order.involution_group (d + 2)))) ∪
      ⋃ p : Fin (D + 2), ⋃ u : V, Set.image2 (fun a b => σ a * gen p * σ b)
        ((fun g => minimal_poly_product ε v g) '' (sub_2 T : Set (Order.involution_group (d + 2))))
        ((fun g => minimal_poly_product ε u g) '' (sub_2 T : Set (Order.involution_group (d + 2))))).Finite :=
    ((cocycle_image_finite hW ε hypothesis_implies_triviality hε hclosed v).image σ).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun u =>
        (cocycle_image_finite hW ε hypothesis_implies_triviality hε hclosed v).image2 _ (cocycle_image_finite hW ε hypothesis_implies_triviality hε hclosed u))
  by_contra hnc
  refine Set.infinite_range_of_injective ((feasible_set_def.chain D V ε' S v).1 hnc).1 (hF.subset ?_)
  rintro _ ⟨n, rfl⟩
  rcases hinv _ (zpow_mem (mem_cocycle_weight_difference_2 S) n) with
    ⟨g, hg, -, hx⟩ | ⟨p, -, -, u, -, g, hg, rfl, g', hg', -, hx⟩
  · exact Or.inl ⟨_, ⟨g, hg, rfl⟩, hx.symm⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨transport_vertex ε v g,
      ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, hx.symm⟩⟩⟩)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
