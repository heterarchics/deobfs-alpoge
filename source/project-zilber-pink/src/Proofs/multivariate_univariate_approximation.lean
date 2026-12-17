import Proofs.automorphic_forms_symplectic

set_option autoImplicit false
namespace automorphic_forms.lift_property_through_extension
open automorphic_forms.sl2_triple_structure_analytic_structural_axioms Set

theorem multivariate_to_univariate_approximation_instance_multivariate_univariate_approximation (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) : lift_property_through_extension := by
  intro A X S D 𝓕 is_toric_image_set hN hS0 hS hD h
  obtain ⟨i_two_ge_one, -, -, iterate_four_eq_compose, -⟩ := n1 A X 𝓕 hN
  have cS : ring_like_structure_on_relation X 𝓕 S := (hS0.1 S hS).1
  have sum_weighted : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have bounded_of_succ : ∀ Z, ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨sum_weighted u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, ring_like_structure_on_relation D 𝓕 Y → ∃ Z, ring_like_structure_on_relation X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, i_two_ge_one _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨sum_weighted (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, ring_like_structure_on_relation X 𝓕 Z → ring_like_structure_on_relation X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → W ⊆ S → is_irreducible_component_irreducible_component_dimension_3 D 𝓕 (W ∩ D) := fun W w c =>
    ⟨bounded_of_succ W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, one_le_y_x, -, rfl⟩ := up Y y
        obtain ⟨Z, integer_matrix_one, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z one_le_y_x integer_matrix_one (h W _ w.1 (hN.union _ _ one_le_y_x integer_matrix_one) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, is_irreducible_component_irreducible_component_dimension_3 D 𝓕 Y → ∃ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (bounded_of_succ Y a) (bounded_of_succ Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, ring_like_structure_on_relation X 𝓕 Z → Z ⊆ S → irreducible_chain_indices D 𝓕 (Z ∩ D) = irreducible_chain_indices X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, matrix_right_inverse, matrix_left_inverse⟩ => by
      choose W w_of_EE_identity w_of_WEx_identity W_cubed_zero using fun i => s2 _ (matrix_left_inverse i).1
      exact ⟨W, fun i i' u => (lt (w_of_EE_identity i).1 (w_of_EE_identity i').1 (w_of_WEx_identity i) (w_of_WEx_identity i')).1 (by rw [W_cubed_zero, W_cubed_zero]; exact matrix_right_inverse u),
        fun i => ⟨w_of_EE_identity i, (le (w_of_EE_identity i).1 z (w_of_WEx_identity i)).1 (by rw [W_cubed_zero]; exact (matrix_left_inverse i).2)⟩⟩,
    fun ⟨k, matrix_right_inverse, matrix_left_inverse⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (matrix_left_inverse i).1.1 (matrix_left_inverse i').1.1 ((matrix_left_inverse i).2.trans c)
      ((matrix_left_inverse i').2.trans c)).2 (matrix_right_inverse u), fun i => ⟨s1 _ (matrix_left_inverse i).1 ((matrix_left_inverse i).2.trans c), inter_subset_inter_left _ (matrix_left_inverse i).2⟩⟩⟩
  have good_dim : ∀ Z, ring_like_structure_on_relation X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have relation_monotone_zero_level : ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → W ⊆ S →
      codimension_irreducible_component_dimension_3 D 𝓕 (fun Y => ∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, sum_bounded_by_next_growth⟩ := hS0.2 W w
    have tsum_power_series : T ⊆ S := sum_bounded_by_next_growth ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, tsum_power_series, rfl⟩, inter_subset_inter_left _ t2, good_dim T (hS0.1 T t1).1 tsum_power_series⟩, by
        rintro _ ⟨_, ⟨T', u1, double_submodule_via_product, rfl⟩, triple_product_of_t_minus_one_is_zero, rfl⟩
        rw [good_dim T' (hS0.1 T' u1).1 double_submodule_via_product]
        exact iterate_four_eq_compose _ _ (sum_bounded_by_next_growth ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 triple_product_of_t_minus_one_is_zero⟩)⟩
    have b : IsLeast {n | ∃ T, is_toric_image_set T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, double_submodule_via_product, rfl⟩; exact iterate_four_eq_compose _ _ (sum_bounded_by_next_growth ⟨u1, double_submodule_via_product⟩)⟩
    unfold codimension_irreducible_component_dimension_3
    rw [a.csInf_eq, b.csInf_eq, good_dim W w.1 c]
  have sigma_embedding_s_component : irreducible_chain_indices D 𝓕 D = irreducible_chain_indices X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ bounded_of_succ ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, sigma_embedding_s_component, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, one_le_y_x, -, rfl⟩ := up Y y
    obtain ⟨Z, integer_matrix_one, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact bounded_of_succ _ (hN.union _ _ one_le_y_x integer_matrix_one)
  · obtain ⟨Z, ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩, m⟩ := hN.wf {Z | ring_like_structure_on_relation X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, power_p_minus_one_in_closure, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a integer_matrix_one b).1 u))
  · show BddAbove (irreducible_chain_indices D 𝓕 D)
    rw [sigma_embedding_s_component]
    refine BddAbove.mono (t := irreducible_chain_indices X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, matrix_right_inverse, matrix_left_inverse⟩
    exact ⟨k, matrix_right_inverse, fun i => ⟨(matrix_left_inverse i).1, (matrix_left_inverse i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, sum_bounded_by_next_growth⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, sum_bounded_by_next_growth ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, double_submodule_via_product, rfl⟩, triple_product_of_t_minus_one_is_zero⟩
    exact inter_subset_inter_left _ (sum_bounded_by_next_growth ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 triple_product_of_t_minus_one_is_zero⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← relation_monotone_zero_level W w c, ← relation_monotone_zero_level W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end automorphic_forms.lift_property_through_extension
