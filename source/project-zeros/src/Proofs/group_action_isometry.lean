module

public import Proofs.bounded_admissible_set
public import Proofs.equivariant_lattice_pairing
public import Proofs.step_membership_equivariance

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.bilinear_lipschitz_and_group_action

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem support_subset_under_scaling {h : Ext L} {I : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (c : ℝ≥0) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (c • x) := by
  intro g I' hg hd
  have e : h.W.cyclic_permutation g x = x := hx g I' hg hd
  show h.W.cyclic_permutation g (c • x) = c • x
  rw [h.W.action_commutes_with_smul, e]

theorem support_of_sum {h : Ext L} {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.cyclic_permutation g x = x := hx g I' hg hd
  have e' : h.W.cyclic_permutation g x' = x' := hx' g I' hg hd
  show h.W.cyclic_permutation g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.action_preserves_addition_admissible_group_action, e, e']

theorem group_action_isometry_bilinear_lipschitz_and_group_action {h : Ext L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.action_isometry_admissible_group_action g).dist_eq x x'

theorem group_action_preserves_norm {h : Ext L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  show dist (h.W.cyclic_permutation g x) 0 = dist x 0
  calc dist (h.W.cyclic_permutation g x) 0 = dist (h.W.cyclic_permutation g x) (h.W.cyclic_permutation g 0) := by rw [h.W.action_fixes_zero]
    _ = dist x 0 := (h.W.action_isometry_admissible_group_action g).dist_eq x 0

theorem group_action_preserves_component {h : Ext L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : (g • x).step_mean = x.step_mean := h.W.invariant_under_group_action_admissible_group_action_2 g x

theorem group_action_distributes_over_smul_add {h : Ext L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.cyclic_permutation g (c • (a ⊞₂ b)) = c • (h.W.cyclic_permutation g a ⊞₂ h.W.cyclic_permutation g b)
  rw [h.W.action_commutes_with_smul, h.W.action_preserves_addition_admissible_group_action]

theorem group_action_commutes_with_smul_bilinear_lipschitz_and_group_action {h : Ext L} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.action_commutes_with_smul g c a

theorem finite_set_union_of_list {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) :
    ∃ J₀ : Finset pair_index_type_entropy_decomposition_determinant, ∀ x ∈ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, left_kernel_of_one_minus_eps⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (left_kernel_of_one_minus_eps x hx).mono Finset.subset_union_right

theorem fixed_point_action_commutes_with_bilinear_form {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} (s : galois_descent_data_galois_descent_heights h p) (σ : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    (hσ : (h.universal_parametrization_main p).map_X_group_action_on_points σ s.def_height_bounds_and_constructions_3 = s.def_height_bounds_and_constructions_3) (Y X : h.W.M.F) :
    (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term s.def_height_bounds_and_constructions_3 (σ • Y) ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R s.def_height_bounds_and_constructions_3 (σ • X)) =
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term s.def_height_bounds_and_constructions_3 Y ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R s.def_height_bounds_and_constructions_3 X) := by
  have ball_bounded_prop : (h.universal_parametrization_main p).map_X_group_action_on_points σ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) s.def_height_bounds_and_constructions_3 X) = upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) s.def_height_bounds_and_constructions_3 (h.W.cyclic_permutation σ X) := by
    rw [action_commutes_with_approximation_and_galois_module_lifting (h.block_diagonal_matrix_house_bound_infrastructure p) (h.universal_parametrization_main p) (⟨h.W.act, h.W.log_bound_invariant⟩ : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) h.W.M)
      (h.action_commutes_with_submodule_map p) σ s.def_height_bounds_and_constructions_3 X, hσ] <;> rfl
  have e1 := equivariant_group_action_distance.S_b_invariant h p σ Y (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) s.def_height_bounds_and_constructions_3 X)
  have e2 := equivariant_group_action_distance.S_b_invariant h p σ Y s.def_height_bounds_and_constructions_3
  rw [ball_bounded_prop] at e1
  rw [hσ] at e2
  show (h.pair_equiv_fin_mul p).b (h.W.cyclic_permutation σ Y) (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) s.def_height_bounds_and_constructions_3 (h.W.cyclic_permutation σ X)) - (h.pair_equiv_fin_mul p).b (h.W.cyclic_permutation σ Y) s.def_height_bounds_and_constructions_3 =
    (h.pair_equiv_fin_mul p).b Y (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) s.def_height_bounds_and_constructions_3 X) - (h.pair_equiv_fin_mul p).b Y s.def_height_bounds_and_constructions_3
  rw [e1, e2]

theorem cylinder_map_move_renames {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : mirror_pair_structure h p ℓ A ρ o) {y u : h.W.M.F} (h_y_le_u_sq : (y, u) ∈ perturbed_pair_set h.toExt ℓ o)
    {z w : h.W.M.F} (hz : choice_admissibility h.toExt ρ z) (hw : choice_admissibility h.toExt ρ w)
    (hap : approximable_by_cones h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset pair_index_type_entropy_decomposition_determinant), support_function_maximizer_membership J ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z₁ ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J w₁ ∧
      is_zero_element u₁ ∧ is_zero_element z₁ ∧ is_zero_element w₁ ∧ norm_from_origin z₁ ≤ ρ ∧ norm_from_origin w₁ ≤ ρ ∧
      dist u₁ ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) ≤ U.θ ∧ norm_from_origin ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) ≤ ρ ∧
      U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • (u ⊞₂ w))) - U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • w)) =
        (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 z₁ ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 (A • (u₁ ⊞₂ w₁))) -
          (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 z₁ ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := h_y_le_u_sq
  have h_eval_ne_zero_2 : u.step_mean = 0 := hu0
  have h_scalar_mul : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, j_squared_eq_neg_one, -, h_mul_le_mul_21, h_orthogonal_8⟩ := exists_power_r_divisors h.toExt hap g⁻¹ U.I₀
  have hku := h_mul_le_mul_21 u (Set.mem_singleton u)
  have h_k_lt_z : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • z) := h_orthogonal_8 z (by simp)
  have h_nk_plus_k_bound : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • w) := h_orthogonal_8 w (by simp)
  obtain ⟨g1, hg1⟩ := (construct_from_ext h.toExt).spec (I ∪ J ∪ U.I₀)
  have h_proj_onto_lie : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have h_sum_identity : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have h_lift_vanishing : (construct_from_ext h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono h_proj_onto_lie)
  have h_phi_prop_2 : (construct_from_ext h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (h_k_lt_z.mono h_sum_identity)
  have hφw : (construct_from_ext h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (h_nk_plus_k_bound.mono h_sum_identity)
  have h_phi_eq : (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 = g1 • (U.mirror_pair_fn i).2 := hg1 _ ((U.line_condition i).2.mono s0)
  have hφ1 : (construct_from_ext h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((construct_from_ext h.toExt).φ (k • u) ⊞₂ (construct_from_ext h.toExt).φ (k • w)) := by
    rw [hg1 _ (support_subset_under_scaling A (support_of_sum (hku.2.mono h_proj_onto_lie) (h_nk_plus_k_bound.mono h_sum_identity))), h_lift_vanishing, hφw, group_action_distributes_over_smul_add]
  have hφ2 : (construct_from_ext h.toExt).φ (A • (k • w)) = A • (construct_from_ext h.toExt).φ (k • w) := by
    rw [hg1 _ (support_subset_under_scaling A (h_nk_plus_k_bound.mono h_sum_identity)), hφw, group_action_commutes_with_smul_bilinear_lipschitz_and_group_action]
  obtain ⟨J₀, hJ₀⟩ := finite_set_union_of_list U.s.node_field_element fun x hx => (U.s.tail_span x hx).imp fun _ hI => hI.2
  obtain ⟨σ, h_trivial_membership, h_sigma_5, h_approx_field, h_integrable_15, -, half_kj_le_sig⟩ := sigma_fixes_and_maps U.s J₀ hJ₀ j_squared_eq_neg_one.symm
  have hσ := fixed_point_action_commutes_with_bilinear_form U.s σ h_trivial_membership
  have hk : ∀ x, U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point x) = U.s.constructed_extension_data.b (k • z) (U.s.constructed_extension_data.base_point (k • x)) := by
    intro x
    rw [spectral_character_approximation.dense_embedding_data.equivariant_linear_map, spectral_character_approximation.dense_embedding_data.S_b_invariant]
  have hB : ∀ x, U.s.constructed_extension_data.b (k • z) (U.s.constructed_extension_data.base_point x) =
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (k • z))
        ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ x)) := by
    intro x
    rw [galois_descent_data_galois_descent_heights.extension_bilinear_form_formula U.s (k • z) (m := U.s.constructed_extension_data.base_point x) (U.s.constructed_extension_data.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound x x).2.1,
      galois_descent_data_galois_descent_heights.embedding_compatibility_equivariant_reduction_and_bilinear_forms] <;> rfl
  refine ⟨i, σ • (construct_from_ext h.toExt).φ (k • u), σ • (construct_from_ext h.toExt).φ (k • z),
    σ • (construct_from_ext h.toExt).φ (k • w), h_approx_field, h_integrable_15, half_kj_le_sig _ h_k_lt_z, half_kj_le_sig _ h_nk_plus_k_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (construct_from_ext h.toExt).φ (k • u)).step_mean = 0
    rw [h_lift_vanishing, group_action_preserves_component, group_action_preserves_component, group_action_preserves_component]
    exact h_eval_ne_zero_2
  · show (σ • (construct_from_ext h.toExt).φ (k • z)).step_mean = 0
    rw [h_phi_prop_2, group_action_preserves_component, group_action_preserves_component, group_action_preserves_component]
    exact hz.1
  · show (σ • (construct_from_ext h.toExt).φ (k • w)).step_mean = 0
    rw [hφw, group_action_preserves_component, group_action_preserves_component, group_action_preserves_component]
    exact hw.1
  · rw [h_phi_prop_2, group_action_preserves_norm, group_action_preserves_norm, group_action_preserves_norm]
    exact hz.2
  · rw [hφw, group_action_preserves_norm, group_action_preserves_norm, group_action_preserves_norm]
    exact hw.2
  · rw [← h_sigma_5 _ (U.line_condition i).2, group_action_isometry_bilinear_lipschitz_and_group_action, h_lift_vanishing, h_phi_eq, group_action_isometry_bilinear_lipschitz_and_group_action, hku.1]
    have e : dist (g⁻¹ • u) (U.mirror_pair_fn i).2 = dist u (g • (U.mirror_pair_fn i).2) := by
      rw [← group_action_isometry_bilinear_lipschitz_and_group_action g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.mirror_pair_fn i).2)
    rw [group_action_isometry_bilinear_lipschitz_and_group_action] at t
    have composite_ceil := (U.Z_satisfies_relation i).2
    rw [dist_comm] at composite_ceil
    linarith
  · rw [h_phi_eq, group_action_preserves_norm]
    exact (U.norm_le i).2
  · calc U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • (u ⊞₂ w))) - U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • w))
        = U.s.constructed_extension_data.b (k • z) (U.s.constructed_extension_data.base_point (A • (k • u ⊞₂ k • w))) -
            U.s.constructed_extension_data.b (k • z) (U.s.constructed_extension_data.base_point (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), group_action_distributes_over_smul_add k A u w, group_action_commutes_with_smul_bilinear_lipschitz_and_group_action k A w]
      _ = (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (k • z))
            ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (k • z))
            ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (k • z))
            ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3
              (A • ((construct_from_ext h.toExt).φ (k • u) ⊞₂ (construct_from_ext h.toExt).φ (k • w)))) -
          (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (k • z))
            ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 (A • (construct_from_ext h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← group_action_distributes_over_smul_add σ A, ← group_action_commutes_with_smul_bilinear_lipschitz_and_group_action σ A, hσ, hσ]

end spectral_character_approximation.matroid_extension.bilinear_lipschitz_and_group_action
