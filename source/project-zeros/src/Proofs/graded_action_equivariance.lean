module

public import Proofs.folded_action_b_function
public import Proofs.rat_integral_functional
public import Proofs.embeddings_frobenius_kernel
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace galois_descent_data_galois_descent_heights

variable {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} (s : galois_descent_data_galois_descent_heights h p)

def block_diagonal_matrix_house_bound_infrastructure : field_bridge_data L (𝓞 L) h.W.M p.1.P p.1.ker_2 :=
  ((h.block_diagonal_matrix_house_bound_infrastructure p).make_from_power s.def_height_bounds_and_constructions_3.pt.1 s.grid_endpoint_in_set.2).comp (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt))
    (chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h.toExt))

def base_tag_true : s.block_diagonal_matrix_house_bound_infrastructure.T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) := induced_action_def s.grid_endpoint_in_set.2 (h.universal_parametrization_main p) pair_shift s.span_implies

theorem action_commutes_with_submodule_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    s.base_tag_true.app g (s.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under S) = s.block_diagonal_matrix_house_bound_infrastructure.stab_preserved_under ((h.W.act.hom g).app κ S) := by
  have hΛ := s.grid_endpoint_in_set.2
  have hcp : (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)).app κ ((h.W.act.hom g).app κ S) =
      (h.W.act.hom (pair_shift g)).app κ ((chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)).app κ S) :=
    (exists_special_homomorphism h.W (ext_implies_approximation_and_galois_module_lifting h.toExt)).choose_spec.2.2 g S
  show (h.universal_parametrization_main p).app (pair_shift g) (truncate_sub hΛ ((h.block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under ((chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)).app κ S))) =
    truncate_sub hΛ ((h.block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under ((chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)).app κ ((h.W.act.hom g).app κ S)))
  rw [hcp, ← h.action_commutes_with_submodule_map p (pair_shift g)]
  have hX : (h.block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under ((chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)).app κ S) ∈ (h.block_diagonal_matrix_house_bound_infrastructure p).T.C κ :=
    ((h.block_diagonal_matrix_house_bound_infrastructure p).approx_dual_basis _).1.1
  unfold truncate_sub
  rw [(h.universal_parametrization_main p).inf_2 (pair_shift g) ((h.block_diagonal_matrix_house_bound_infrastructure p).T.pointwise_bound κ (pow_mem_lattice hΛ κ)) ((h.block_diagonal_matrix_house_bound_infrastructure p).T.power_in_span_2 _ _ hX),
    (h.universal_parametrization_main p).power_2 (pair_shift g) _ _ hX, app_pow_fixed_eq hΛ (h.universal_parametrization_main p) (s.span_implies g) κ]

theorem equivariant_iso_map_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) :
    ∀ S ∈ s.block_diagonal_matrix_house_bound_infrastructure.T.C κ, s.base_tag_true.app g (s.block_diagonal_matrix_house_bound_infrastructure.entropy_dual_of t S) = s.block_diagonal_matrix_house_bound_infrastructure.entropy_dual_of t (s.base_tag_true.app g S) := by
  intro S hS
  exact h.equivariant_iso_map_commute p (pair_shift g) t S hS

theorem basis_reindex_existence : ∃ (R : finite_strict_complete_distance.{0} (algebraic_closure_zmod p.1.P)) (Z : reduction_data_field_valuation_galois s.block_diagonal_matrix_house_bound_infrastructure p.1.ι R) (complexity_ratio : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) R),
    ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
      Z.red ((h.W.act.hom g).app κ S) = (complexity_ratio.hom g).app κ (Z.red S) := by
  haveI : p.1.ker_2.IsMaximal := (kernel_is_maximal_lies_over_p (p.1.P : ℕ) p.1.ι).1
  exact exists_hom_ker_le_subgroup s.block_diagonal_matrix_house_bound_infrastructure p.1.ι rfl s.base_tag_true (⟨h.W.act, h.W.log_bound_invariant⟩ : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) h.W.M)
    s.action_commutes_with_submodule_map s.equivariant_iso_map_commute

def sqrt_2 (y : h.W.M.F) : ℝ := (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y.is_rat_of) s.def_height_bounds_and_constructions_3

namespace bilinear_form_decomposition_and_annihilators

theorem zero_norm_implies_identity {y : h.W.M.F} (hy : y.step_mean = 0) : y.is_rat_of = y := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [hy, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]

theorem phi_commutes_with_scaling (y : h.W.M.F) (c : ℝ) :
    (construct_from_ext h.toExt).φ (y.translate_step c) = ((construct_from_ext h.toExt).φ y).translate_step c :=
  step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ fun a _ => by
    simp only [construct_from_ext, apply_chosen_hom_to_element, finite_strict_complete_distance.isometry_step_commutes, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]

theorem bilinear_form_invariant_under_projection (y : h.W.M.F) (n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y.is_rat_of) n = (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y) n := by
  have e : y.is_rat_of = y.translate_step (-y.step_mean) := rfl
  rw [e, phi_commutes_with_scaling]
  have := (h.pair_equiv_fin_mul p).b_scales_linearly 1 (-y.step_mean) ((construct_from_ext h.toExt).φ y) n
  simpa using this

theorem kernel_element_maps_to_kernel {n : s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.lub_value n = 0) :
    (h.pair_equiv_fin_mul p).lub_value (application s.grid_endpoint_in_set.2 n) = 0 := by
  have hΛ : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value s.def_height_bounds_and_constructions_3.pt.1 = 0 := s.grid_endpoint_in_set.1
  have e : ((h.block_diagonal_matrix_house_bound_infrastructure p).T.make_from_power s.def_height_bounds_and_constructions_3.pt.1 s.grid_endpoint_in_set.2).toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1 = 0 := hn
  rw [measure_L_subtracts_power s.grid_endpoint_in_set.2 n.pt.2, hΛ] at e
  have ht : (application s.grid_endpoint_in_set.2 n).pt.1 = n.pt.1 := localization_map_fst s.grid_endpoint_in_set.2 n
  show (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (application s.grid_endpoint_in_set.2 n).pt.1 = 0
  calc (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value (application s.grid_endpoint_in_set.2 n).pt.1 = (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1 :=
        congrArg _ ht
    _ = 0 := by simpa using e

theorem bilinear_form_decomposition_bilinear_form_decomposition_and_annihilators (y : h.W.M.F) {n : s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.lub_value n = 0) :
    s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b y n = (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y) (application s.grid_endpoint_in_set.2 n) -
      (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y) s.def_height_bounds_and_constructions_3 := by
  have e1 := comp_bilinear_form ((h.block_diagonal_matrix_house_bound_infrastructure p).make_from_power s.def_height_bounds_and_constructions_3.pt.1 s.grid_endpoint_in_set.2) (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt))
    (chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h.toExt)) y n
  have e2 := fiber_b_difference_formula s.grid_endpoint_in_set.2 s.grid_endpoint_in_set.1 ((construct_from_ext h.toExt).φ y) (kernel_element_maps_to_kernel s hn)
  have eval_rename_sum_inr_eq_aeval_map : (application s.grid_endpoint_in_set.2).symm (application s.grid_endpoint_in_set.2 n) = n := (application s.grid_endpoint_in_set.2).symm_apply_apply n
  refine e1.trans (Eq.trans ?_ e2)
  exact congrArg (((h.block_diagonal_matrix_house_bound_infrastructure p).make_from_power s.def_height_bounds_and_constructions_3.pt.1 s.grid_endpoint_in_set.2).pair_equiv_fin_mul.b ((construct_from_ext h.toExt).φ y)) eval_rename_sum_inr_eq_aeval_map.symm

end bilinear_form_decomposition_and_annihilators

theorem span_single : ∀ x x' : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.W.F x) (h.W.F x') →
    ∀ n : s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.lub_value n = 0 →
      s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b (h.W.F x) n + s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b (h.W.F x') n ≤ 0 := by
  intro x x' hx hx' h_le_two_s_minus_t n hn
  rw [bilinear_form_decomposition_and_annihilators.bilinear_form_decomposition_bilinear_form_decomposition_and_annihilators s _ hn, bilinear_form_decomposition_and_annihilators.bilinear_form_decomposition_bilinear_form_decomposition_and_annihilators s _ hn]
  have h1 := bilinear_form_sum_nonpositive_equivariant_reduction_and_bilinear_forms (h := h) (p := p) hx hx' h_le_two_s_minus_t _ (bilinear_form_decomposition_and_annihilators.kernel_element_maps_to_kernel s hn)
  have h2 := s.bilinear_form_sum_nonneg_at_approx hx hx' h_le_two_s_minus_t
  linarith

theorem offset_invariant_under_scalar_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : s.sqrt_2 (g • y) = s.sqrt_2 y := by
  have e1 : (g • y).is_rat_of = g • y.is_rat_of := by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
    rw [h.W.commutes_with_group_action, h.W.invariant_under_group_action_admissible_group_action_2]
  have e2 : (construct_from_ext h.toExt).φ (g • y.is_rat_of) = pair_shift g • (construct_from_ext h.toExt).φ y.is_rat_of :=
    equivariant_map_commutes_with_smul_approximation_and_galois_module_lifting _ g y.is_rat_of
  have hfix : (h.universal_parametrization_main p).map_X_group_action_on_points (pair_shift g) s.def_height_bounds_and_constructions_3 = s.def_height_bounds_and_constructions_3 := filtration_data_field_galois_approximation.ext (Subtype.ext (s.span_implies g))
  have := masking_structure.S_b_invariant h p (pair_shift g) ((construct_from_ext h.toExt).φ y.is_rat_of) s.def_height_bounds_and_constructions_3
  rw [hfix] at this
  unfold sqrt_2
  rw [e1, e2, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact this

theorem offset_lipschitz_on_vanishing_subspace (y y' : h.W.M.F) (hy : y.step_mean = 0) (hy' : y'.step_mean = 0) :
    |s.sqrt_2 y - s.sqrt_2 y'| ≤ dist y y' * s.edge_length := by
  unfold sqrt_2
  rw [bilinear_form_decomposition_and_annihilators.zero_norm_implies_identity hy, bilinear_form_decomposition_and_annihilators.zero_norm_implies_identity hy']
  set a := (construct_from_ext h.toExt).φ y
  set a' := (construct_from_ext h.toExt).φ y'
  have hl := ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound a a').2.2.2.2 s.def_height_bounds_and_constructions_3 filtration_data_field_galois_approximation.o s.grid_endpoint_in_set.1 (h.pair_equiv_fin_mul p).rank_zero_eq_zero
  simp only [theory_with_continuous_lub.b_at_origin_is_zero, sub_zero] at hl
  have hiso : dist a a' = dist y y' := by
    show dist (apply_chosen_hom_to_element _ y) (apply_chosen_hom_to_element _ y') = dist y y'
    exact (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation _ (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h.toExt) Unit A)).dist_eq y y'
  have hc : dist a.is_rat_of a'.is_rat_of ≤ dist y y' := by
    have e := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps (h.pair_equiv_fin_mul p).sub_unit_trivial a a'
    rw [hiso] at e
    nlinarith [dist_nonneg (x := a.is_rat_of) (y := a'.is_rat_of), dist_nonneg (x := y) (y := y'),
      sq_nonneg (a.step_mean - a'.step_mean)]
  have hd : dist s.def_height_bounds_and_constructions_3 filtration_data_field_galois_approximation.o ≤ s.edge_length := s.dist_leq_l1_bound
  calc _ ≤ dist a.is_rat_of a'.is_rat_of * dist s.def_height_bounds_and_constructions_3 filtration_data_field_galois_approximation.o := hl
    _ ≤ dist y y' * s.edge_length :=
      mul_le_mul hc hd dist_nonneg dist_nonneg

theorem offset_at_zero : s.sqrt_2 0 = 0 := by
  have e : (construct_from_ext h.toExt).φ (0 : h.W.M.F) = 0 :=
    finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h.toExt) Unit A)
  have h0 : (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ 0) s.def_height_bounds_and_constructions_3 = 0 := by
    rw [e]
    exact busemann_at_zero s.grid_endpoint_in_set.1
  exact (bilinear_form_decomposition_and_annihilators.bilinear_form_invariant_under_projection (p := p) 0 s.def_height_bounds_and_constructions_3).trans h0

theorem offset_lower_bound (y : h.W.M.F) (hy : y.step_mean = 0) : -(norm_from_origin (proj_onto_set y) * s.edge_length) ≤ s.sqrt_2 y := by
  unfold sqrt_2
  rw [bilinear_form_decomposition_and_annihilators.zero_norm_implies_identity hy]
  exact s.bilinear_form_lower_bound_equivariant_reduction_and_bilinear_forms hy

theorem offset_factors_through_projection (y : h.W.M.F) : s.sqrt_2 y = s.sqrt_2 y.is_rat_of := by
  unfold sqrt_2
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent (h.pair_equiv_fin_mul p).sub_unit_trivial]

theorem link_exists_lift : ∀ n' : s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.lub_value n' = 0 →
    ∃ n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, (h.pair_equiv_fin_mul p).lub_value n = 0 ∧
      ∀ y : h.W.M.F, (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y) n = s.sqrt_2 y + s.block_diagonal_matrix_house_bound_infrastructure.pair_equiv_fin_mul.b y n' := by
  intro n' hn'
  refine ⟨application s.grid_endpoint_in_set.2 n', bilinear_form_decomposition_and_annihilators.kernel_element_maps_to_kernel s hn', fun y => ?_⟩
  have ho : s.sqrt_2 y = (h.pair_equiv_fin_mul p).b ((construct_from_ext h.toExt).φ y) s.def_height_bounds_and_constructions_3 := bilinear_form_decomposition_and_annihilators.bilinear_form_invariant_under_projection (p := p) y s.def_height_bounds_and_constructions_3
  rw [bilinear_form_decomposition_and_annihilators.bilinear_form_decomposition_bilinear_form_decomposition_and_annihilators s y hn', ho]
  ring

def constructed_extension_data : dense_embedding_data h (construct_from_ext h.toExt) p where
  block_diagonal_matrix_house_bound_infrastructure := s.block_diagonal_matrix_house_bound_infrastructure
  R := s.basis_reindex_existence.choose
  res := s.basis_reindex_existence.choose_spec.choose
  universal_parametrization_main := s.base_tag_true
  action_commutes_with_submodule_map := s.action_commutes_with_submodule_map
  equivariant_iso_map_commute := s.equivariant_iso_map_commute
  extend_y_to_sum_type := s.basis_reindex_existence.choose_spec.choose_spec.choose
  commutes_with_action_lattice_configuration_box_element := s.basis_reindex_existence.choose_spec.choose_spec.choose_spec
  line := s.span_single
  len := s.edge_length
  approximation_bound_nonneg := s.approximation_bound_nonneg
  off := s.sqrt_2
  offset_invariant_under_scalar_action := s.offset_invariant_under_scalar_action
  offset_lipschitz_on_vanishing_subspace := s.offset_lipschitz_on_vanishing_subspace
  offset_at_zero := s.offset_at_zero
  offset_lower_bound := s.offset_lower_bound
  offset_factors_through_projection := s.offset_factors_through_projection
  link := s.link_exists_lift

theorem extension_len_equals_constant : s.constructed_extension_data.len = s.edge_length := rfl

theorem extension_source_equals_original : s.constructed_extension_data.block_diagonal_matrix_house_bound_infrastructure = s.block_diagonal_matrix_house_bound_infrastructure := rfl

theorem embedding_compatibility_equivariant_reduction_and_bilinear_forms (z : h.W.M.F) :
    application s.grid_endpoint_in_set.2 (s.constructed_extension_data.base_point z) = upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ z) := by
  rw [tower_action_unfold s.grid_endpoint_in_set.2]
  exact congrArg (application s.grid_endpoint_in_set.2) (comp_eval_x ((h.block_diagonal_matrix_house_bound_infrastructure p).make_from_power s.def_height_bounds_and_constructions_3.pt.1 s.grid_endpoint_in_set.2)
    (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h.toExt)) (chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h.toExt)) z)

theorem extension_bilinear_form_formula (y : h.W.M.F) {m : s.constructed_extension_data.X} (hm : s.constructed_extension_data.lub_value m = 0) :
    s.constructed_extension_data.b y m = (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ y) (application s.grid_endpoint_in_set.2 m) := by
  exact bilinear_form_decomposition_and_annihilators.bilinear_form_decomposition_bilinear_form_decomposition_and_annihilators s y hm

end galois_descent_data_galois_descent_heights

end spectral_character_approximation.matroid_extension
