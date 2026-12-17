module

public import Proofs.bounded_admissible_set
public import Proofs.descent_convergence_norm
public import Proofs.equivariant_lattice_pairing
public import Proofs.rat_integral_functional
public import Proofs.normed_cone_structure
public import Proofs.ball_truncation_lattice
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

namespace norm_group_action_properties

section Cone

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem norm_eq_dist_zero_norm_group_action_properties (x : X) : norm_from_origin x = dist 0 x := by
  have e := dist_op_right (0 : X) x
  rw [midpoint_zero_left] at e
  exact e.symm

theorem norm_triangle_ineq_norm_group_action_properties (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  rw [norm_eq_dist_zero_norm_group_action_properties, norm_eq_dist_zero_norm_group_action_properties]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem norm_subadditive_norm_group_action_properties (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have e := op_lipschitz x y 0 0
  rw [midpoint_zero_left, dist_comm (x ⊞₂ y), ← norm_eq_dist_zero_norm_group_action_properties, dist_comm x, dist_comm y, ← norm_eq_dist_zero_norm_group_action_properties,
    ← norm_eq_dist_zero_norm_group_action_properties] at e
  exact e

end Cone
section section_context_3

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X] (S : retraction_structure 𝔏 X)

theorem bilinear_lipschitz_y {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y)
    (hy' : is_zero_element y') : |S.defect_term n y m - S.defect_term n y' m| ≤ dist y y' * dist m n := by
  have e := S.b_lipschitz m hm n hn y y' hy hy'
  have h1 : S.defect_term n y m - S.defect_term n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold retraction_structure.defect_term; ring
  rw [h1]
  exact e

theorem bilinear_lipschitz_m {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : is_zero_element y) :
    |S.defect_term n y m - S.defect_term n y m'| ≤ norm_from_origin y * dist m m' := by
  have e := S.b_lipschitz m hm m' hm' y 0 hy step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  rw [S.prime_pl_coeff_zero m hm, S.prime_pl_coeff_zero m' hm'] at e
  have h1 : S.defect_term n y m - S.defect_term n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold retraction_structure.defect_term; ring
  rw [h1, norm_eq_dist_zero_norm_group_action_properties, dist_comm 0 y]
  exact e

theorem bilinear_approximate_additivity {Λ : X} (hΛ : Λ ∈ S.term_index_type) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : step_function_structure_entropy_decomposition_determinant 𝔏} (cayley_transform_cayley_transform_exponential : is_zero_element y) (char_zero_extension : is_zero_element z) (curry_pair : is_zero_element u)
    (mk_renaming_perm : is_zero_element w) (y_chain_of_boxes : is_zero_element y') (h_good_subset_z : is_zero_element z') (h_indexed_function : is_zero_element u') (h_solution_bundle : is_zero_element w')
    (vanishing_on_invertible_R_matrices : dist y y' ≤ θ) (decode_integer_from_nat : dist z z' ≤ θ) (du : dist u u' ≤ θ) (downward_map : dist w w' ≤ θ)
    (ny : norm_from_origin y' ≤ ρ) (relative_valuation : norm_from_origin u' ≤ ρ) (nz : norm_from_origin z ≤ ρ) (perturbation_weight : norm_from_origin w ≤ ρ)
    (h' : S.defect_term Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.defect_term Λ y' (S.R Λ (A • u')) + S.defect_term Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.defect_term Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.defect_term Λ y (S.R Λ (A • u)) + S.defect_term Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have one_point_weighted_sum_probabilistic_independence_bounds : Λ ∈ S.Z := S.cartan_matrix_subset hΛ
  have tuple_x : ∀ {a b : step_function_structure_entropy_decomposition_determinant 𝔏}, is_zero_element a → is_zero_element b → is_zero_element (a ⊞₂ b) := fun ha hb => by
    unfold is_zero_element at *
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ha, hb, add_zero]
  have cs : ∀ {a : step_function_structure_entropy_decomposition_determinant 𝔏}, is_zero_element a → is_zero_element (A • a) := fun ha => retraction_structure.scalar_mul_preserves_regular ha A
  have mem : ∀ {a : step_function_structure_entropy_decomposition_determinant 𝔏}, is_zero_element a → S.R Λ a ∈ S.Z := fun ha => S.mem_z Λ hΛ _ ha
  have convex_combination_reflexive : ∀ {a : step_function_structure_entropy_decomposition_determinant 𝔏}, is_zero_element a → dist (S.R Λ (A • a)) Λ = A * norm_from_origin a := fun ha => by
    rw [S.dist_eq_norm_2 Λ hΛ _ (cs ha), normed_smul_metric_space.norm_smul_nnreal]
  have h_good_subset_pair : ∀ {a b : step_function_structure_entropy_decomposition_determinant 𝔏}, is_zero_element a → is_zero_element b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← normed_smul_metric_space.dist_smul_nnreal]
    exact S.retraction_lipschitz_2 Λ hΛ _ _ (cs ha) (cs hb)
  have norm_sup : (0 : ℝ) ≤ A := A.2
  have h_norm_y_bound : norm_from_origin y ≤ ρ + θ := by linarith [norm_triangle_ineq_norm_group_action_properties y y']
  have nonvanishing_exists : norm_from_origin z' ≤ ρ + θ := by linarith [norm_triangle_ineq_norm_group_action_properties z' z, dist_comm z z']
  have h_norm_bound_37 : norm_from_origin (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [norm_subadditive_norm_group_action_properties u w, norm_triangle_ineq_norm_group_action_properties u u']
  have norm_bound_3 : norm_from_origin (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [norm_subadditive_norm_group_action_properties u' w', norm_triangle_ineq_norm_group_action_properties w' w, dist_comm w w']
  have norm_subadditive_bound : norm_from_origin (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [norm_subadditive_norm_group_action_properties y' z']
  have h_dist_bound_30 : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [op_lipschitz y z y' z']
  have h_shift_dist_2 : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [op_lipschitz u w u' w']
  have idempotent_commutes_with_a := bilinear_lipschitz_y S one_point_weighted_sum_probabilistic_independence_bounds (mem (cs (tuple_x curry_pair mk_renaming_perm))) (tuple_x cayley_transform_cayley_transform_exponential char_zero_extension) (tuple_x y_chain_of_boxes h_good_subset_z)
  rw [convex_combination_reflexive (tuple_x curry_pair mk_renaming_perm)] at idempotent_commutes_with_a
  have h_snd_eq := idempotent_commutes_with_a.trans (mul_le_mul h_dist_bound_30 (mul_le_mul_of_nonneg_left h_norm_bound_37 norm_sup)
    (mul_nonneg norm_sup (norm_nonneg_normed_cone_structure_3 _)) (by linarith))
  have matrix_dim := bilinear_lipschitz_m S (n := Λ) (mem (cs (tuple_x curry_pair mk_renaming_perm))) (mem (cs (tuple_x h_indexed_function h_solution_bundle))) (tuple_x y_chain_of_boxes h_good_subset_z)
  have h_b_eq_2 := matrix_dim.trans (mul_le_mul norm_subadditive_bound ((h_good_subset_pair (tuple_x curry_pair mk_renaming_perm) (tuple_x h_indexed_function h_solution_bundle)).trans
    (mul_le_mul_of_nonneg_left h_shift_dist_2 norm_sup)) dist_nonneg (by linarith))
  have e_map_i_idempotent := bilinear_lipschitz_y S one_point_weighted_sum_probabilistic_independence_bounds (mem (cs h_indexed_function)) y_chain_of_boxes cayley_transform_cayley_transform_exponential
  rw [convex_combination_reflexive h_indexed_function] at e_map_i_idempotent
  have h_dist_bound_chain := e_map_i_idempotent.trans (mul_le_mul ((dist_comm y' y).trans_le vanishing_on_invertible_R_matrices) (mul_le_mul_of_nonneg_left relative_valuation norm_sup)
    (mul_nonneg norm_sup (norm_nonneg_normed_cone_structure_3 _)) hθ)
  have finset_product_norm_ratio := bilinear_lipschitz_m S (n := Λ) (mem (cs h_indexed_function)) (mem (cs curry_pair)) cayley_transform_cayley_transform_exponential
  have h_norm_ratio_le := finset_product_norm_ratio.trans (mul_le_mul h_norm_y_bound ((h_good_subset_pair h_indexed_function curry_pair).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) norm_sup)) dist_nonneg (by linarith))
  have eval_shifted := bilinear_lipschitz_y S one_point_weighted_sum_probabilistic_independence_bounds (mem (cs (tuple_x h_indexed_function h_solution_bundle))) h_good_subset_z char_zero_extension
  rw [convex_combination_reflexive (tuple_x h_indexed_function h_solution_bundle)] at eval_shifted
  have h_trans_bound_2 := eval_shifted.trans (mul_le_mul ((dist_comm z' z).trans_le decode_integer_from_nat) (mul_le_mul_of_nonneg_left norm_bound_3 norm_sup)
    (mul_nonneg norm_sup (norm_nonneg_normed_cone_structure_3 _)) hθ)
  have eg := bilinear_lipschitz_m S (n := Λ) (mem (cs (tuple_x h_indexed_function h_solution_bundle))) (mem (cs (tuple_x curry_pair mk_renaming_perm))) char_zero_extension
  have mul_le_trans := eg.trans (mul_le_mul nz ((h_good_subset_pair (tuple_x h_indexed_function h_solution_bundle) (tuple_x curry_pair mk_renaming_perm)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le h_shift_dist_2) norm_sup)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg norm_sup hθ) hρ, mul_nonneg (mul_nonneg norm_sup hθ) hθ]
  linarith [(abs_sub_le_iff.1 h_snd_eq).1, (abs_sub_le_iff.1 h_b_eq_2).1, (abs_sub_le_iff.1 h_dist_bound_chain).1,
    (abs_sub_le_iff.1 h_norm_ratio_le).1, (abs_sub_le_iff.1 h_trans_bound_2).1, (abs_sub_le_iff.1 mul_le_trans).1]

end section_context_3
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem smul_additive (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact h.W.action_preserves_addition_admissible_group_action g x y

theorem group_action_commutes_with_smul_norm_group_action_properties (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact h.W.action_commutes_with_smul g t x

theorem group_action_preserves_norm_group_action_properties_2 (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : (g • x).step_mean = x.step_mean := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact h.W.invariant_under_group_action_admissible_group_action_2 g x

theorem group_action_isometry_norm_group_action_properties (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.action_isometry_admissible_group_action g).dist_eq x y

theorem group_action_fixes_zero_norm_group_action_properties (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : g • (0 : h.W.M.F) = 0 := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact h.W.action_fixes_zero g

theorem group_action_preserves_norm_group_action_properties_3 (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : norm_from_origin (g • x) = norm_from_origin x := by
  rw [norm_eq_dist_zero_norm_group_action_properties, norm_eq_dist_zero_norm_group_action_properties]
  conv_lhs => rw [← group_action_fixes_zero_norm_group_action_properties g]
  exact group_action_isometry_norm_group_action_properties g 0 x

theorem group_action_preserves_norm_group_action_properties_4 (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} {R : ℝ} (hy : step_function_threshold_probabilistic_independence_bounds y R) : step_function_threshold_probabilistic_independence_bounds (g • y) R :=
  ⟨by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h.W.step_commutes_with_group_action_admissible_group_action, hy.1]; simp,
    fun a ha => by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h.W.step_commutes_with_group_action_admissible_group_action, hy.2 a ha]; simp⟩

theorem scaling_preserves_norm_group_action_properties {K : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K x) (c : ℝ≥0) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, e]

theorem finite_union_of : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z) →
    ∃ J : Finset pair_index_type_entropy_decomposition_determinant, ∀ z ∈ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := finite_union_of l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (left_kernel_of_one_minus_eps z hz).mono Finset.subset_union_right

theorem phi_additive_norm_group_action_properties (x y : h.W.M.F) : (construct_from_ext h).φ (x ⊞₂ y) = (construct_from_ext h).φ x ⊞₂ (construct_from_ext h).φ y :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h)) (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h) Unit A) x y

theorem phi_homogeneous (t : ℝ≥0) (x : h.W.M.F) : (construct_from_ext h).φ (t • x) = t • (construct_from_ext h).φ x :=
  finite_strict_complete_distance.map_preserves_smul (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h)) (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h) Unit A) t x

theorem phi_isometry (x y : h.W.M.F) : dist ((construct_from_ext h).φ x) ((construct_from_ext h).φ y) = dist x y :=
  (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h)) (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h) Unit A)).dist_eq x y

theorem phi_maps_zero_to_zero : (construct_from_ext h).φ 0 = 0 :=
  finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h)) (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h) Unit A)

theorem phi_preserves_norm_group_action_properties_2 (x : h.W.M.F) : ((construct_from_ext h).φ x).step_mean = x.step_mean := by
  have e := finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h)) (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h) Unit A) x
  unfold step_function_structure_entropy_decomposition_determinant.step_mean
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem phi_preserves_norm_group_action_properties_3 (x : h.W.M.F) : norm_from_origin ((construct_from_ext h).φ x) = norm_from_origin x := by
  rw [norm_eq_dist_zero_norm_group_action_properties, norm_eq_dist_zero_norm_group_action_properties]
  conv_lhs => rw [← phi_maps_zero_to_zero (h := h)]
  exact phi_isometry 0 x

end Ext
section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L}

def group_action_instance (h : masking_structure L) : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) h.W.M := ⟨h.W.act, h.W.log_bound_invariant⟩

theorem equivariant_under_fixed_group_element {Λ : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (σ : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hσ : (h.universal_parametrization_main p).map_X_group_action_on_points σ Λ = Λ)
    (Y X : h.W.M.F) :
    (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term Λ (σ • Y) ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R Λ (σ • X)) =
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term Λ Y ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R Λ X) := by
  have hR : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R Λ (σ • X) =
      (h.universal_parametrization_main p).map_X_group_action_on_points σ ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R Λ X) := by
    show upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) Λ (σ • X) = (h.universal_parametrization_main p).map_X_group_action_on_points σ (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) Λ X)
    rw [action_commutes_with_approximation_and_galois_module_lifting (h.block_diagonal_matrix_house_bound_infrastructure p) (h.universal_parametrization_main p) (group_action_instance h) (h.action_commutes_with_submodule_map p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).b (σ • Y) ((h.universal_parametrization_main p).map_X_group_action_on_points σ n) =
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).b Y n := fun n => masking_structure.S_b_invariant h p σ Y n
  have h_scaled_2 : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).b (σ • Y) Λ = (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold retraction_structure.defect_term
  rw [hR, hb, h_scaled_2]

theorem bilinear_form_compatibility_norm_group_action_properties (s : galois_descent_data_galois_descent_heights h p) (Y X : h.W.M.F) :
    s.constructed_extension_data.b Y (s.constructed_extension_data.base_point X) = (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ Y)
      ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ X)) := by
  have boolean_component_weight : s.constructed_extension_data.lub_value (s.constructed_extension_data.base_point X) = 0 := by
    show s.constructed_extension_data.pair_equiv_fin_mul.lub_value (s.constructed_extension_data.pair_equiv_fin_mul.step_function_map X.is_rat_of) = 0
    have hm : top_val (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [theory_with_continuous_lub.f_of_f_is_identity, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm]
  rw [s.extension_bilinear_form_formula Y boolean_component_weight, s.embedding_compatibility_equivariant_reduction_and_bilinear_forms X]
  rfl

end Block
end norm_group_action_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace mirror_pair_structure

theorem comp_2 (U : mirror_pair_structure h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z w : h.W.M.F, choice_admissibility h.toExt ρ z →
      choice_admissibility h.toExt ρ w → approximable_by_cones h.toExt {y, u} {z, w} →
        U.s.constructed_extension_data.b (y ⊞₂ z) (U.s.constructed_extension_data.base_point (A • (u ⊞₂ w))) ≤
          U.s.constructed_extension_data.b y (U.s.constructed_extension_data.base_point (A • u)) + U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (A • (u ⊞₂ w))) + A * γ := by
  intro y u h_y_le_u_sq z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, h_valuation_bounds⟩ := h_y_le_u_sq
  obtain ⟨k, I, J, left_kernel_of_one_minus_eps, -, hA, hB⟩ := exists_power_r_divisors h.toExt hap g⁻¹ U.I₀
  obtain ⟨aeval_eqns_zero, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have h_k_lt_z : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • z) := hB z (by simp)
  have h_nk_plus_k_bound : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • w) := hB w (by simp)
  have h_delta_bound_3 : 0 ≤ ρ := (norm_nonneg_normed_cone_structure_3 z).trans hz.2
  have h_siegel_exists : 0 ≤ U.θ := U.h_theta_pos.le
  have h_aeval_eq_5 : ∀ Y X : h.W.M.F,
      U.s.constructed_extension_data.b (k • Y) (U.s.constructed_extension_data.base_point (k • X)) = U.s.constructed_extension_data.b Y (U.s.constructed_extension_data.base_point X) := fun Y X => by
    rw [spectral_character_approximation.dense_embedding_data.equivariant_linear_map, spectral_character_approximation.dense_embedding_data.S_b_invariant]
  rw [← h_aeval_eq_5 (y ⊞₂ z), ← h_aeval_eq_5 y, ← h_aeval_eq_5 z]
  simp only [norm_group_action_properties.smul_additive, norm_group_action_properties.group_action_commutes_with_smul_norm_group_action_properties]
  rw [norm_group_action_properties.bilinear_form_compatibility_norm_group_action_properties, norm_group_action_properties.bilinear_form_compatibility_norm_group_action_properties, norm_group_action_properties.bilinear_form_compatibility_norm_group_action_properties]
  simp only [norm_group_action_properties.phi_additive_norm_group_action_properties, norm_group_action_properties.phi_homogeneous]
  have coordinate_satisfies_H : (k • z).step_mean = 0 := by rw [norm_group_action_properties.group_action_preserves_norm_group_action_properties_2]; exact hz.1
  have hw1 : (k • w).step_mean = 0 := by rw [norm_group_action_properties.group_action_preserves_norm_group_action_properties_2]; exact hw.1
  obtain ⟨z₂, h_approx_11, approx_projection, h_proj_remainder, h_proj_approx⟩ := approximation_within_epsilon h.toExt coordinate_satisfies_H h_k_lt_z U.h_theta_pos
  obtain ⟨w₂, scaled_proj_exists, h_approx_projection_3, scaled_proj_witness, h_approx_2⟩ := approximation_within_epsilon h.toExt hw1 h_nk_plus_k_bound U.h_theta_pos
  obtain ⟨J₀, hJ₀⟩ := norm_group_action_properties.finite_union_of U.s.node_field_element (fun z hz => (U.s.tail_span z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, h_sigma_fixes, h_sigma_5, h_approx_field, h_integrable_15, -, half_kj_le_sig⟩ := sigma_fixes_and_maps U.s J₀ hJ₀ left_kernel_of_one_minus_eps.symm
  obtain ⟨capped_dyadic_ratio, gj_nonneg⟩ := (construct_from_ext h.toExt).spec J
  have tail_span : ∀ x : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x → is_zero_element x → is_regular_point x → norm_from_origin x ≤ ρ + U.θ →
      is_zero_element (σ • (construct_from_ext h.toExt).φ x) ∧ is_regular_point (σ • (construct_from_ext h.toExt).φ x) ∧
        norm_from_origin (σ • (construct_from_ext h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (construct_from_ext h.toExt).φ x) ∈ bounded_admissible_set h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have tau_to_symplectic : is_zero_element (σ • (construct_from_ext h.toExt).φ x) := by
      show (σ • (construct_from_ext h.toExt).φ x).step_mean = 0
      rw [norm_group_action_properties.group_action_preserves_norm_group_action_properties_2, norm_group_action_properties.phi_preserves_norm_group_action_properties_2]
      exact hxc
    have bounded_function_finset : step_function_threshold_probabilistic_independence_bounds (σ • (construct_from_ext h.toExt).φ x) a := by
      refine norm_group_action_properties.group_action_preserves_norm_group_action_properties_4 σ ?_
      rw [gj_nonneg x hxJ]
      exact norm_group_action_properties.group_action_preserves_norm_group_action_properties_4 capped_dyadic_ratio ha
    have iterate_99 : norm_from_origin (σ • (construct_from_ext h.toExt).φ x) ≤ ρ + U.θ := by
      rw [norm_group_action_properties.group_action_preserves_norm_group_action_properties_3, norm_group_action_properties.phi_preserves_norm_group_action_properties_3]
      exact hxn
    refine ⟨tau_to_symplectic, ⟨a, bounded_function_finset⟩, iterate_99, fun c hc => ⟨retraction_structure.scalar_mul_preserves_regular tau_to_symplectic c, ⟨c * a, bounded_function_finset.smul c⟩, ?_, h_approx_field,
      h_integrable_15, norm_group_action_properties.scaling_preserves_norm_group_action_properties (half_kj_le_sig x hxJ) c⟩⟩
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact (mul_le_mul_of_nonneg_left iterate_99 c.2).trans hc
  have norm_from_origin_bound : norm_from_origin z₂ ≤ ρ + U.θ := by
    linarith [norm_group_action_properties.norm_triangle_ineq_norm_group_action_properties z₂ (k • z), norm_group_action_properties.group_action_preserves_norm_group_action_properties_3 k z, hz.2, dist_comm z₂ (k • z)]
  have norm_bound_ineq : norm_from_origin w₂ ≤ ρ + U.θ := by
    linarith [norm_group_action_properties.norm_triangle_ineq_norm_group_action_properties w₂ (k • w), norm_group_action_properties.group_action_preserves_norm_group_action_properties_3 k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨h_tail_span_4, h_tail_span_6, h_tail_span_3, h_tail_span⟩ := tail_span z₂ h_proj_remainder h_approx_11 approx_projection norm_from_origin_bound
  obtain ⟨h_tail_span_5, -, h_tail_span_result, h_tail_span_2⟩ := tail_span w₂ scaled_proj_witness scaled_proj_exists h_approx_projection_3 norm_bound_ineq
  have relation_witness : is_zero_element ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) := (U.tree_weight_function.1 _ (U.mem i).1).1
  have h_ring_le_core : is_zero_element ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) := by
    have e := (U.tree_weight_function.1 _ (U.mem i).2.1).1
    unfold is_zero_element at e ⊢
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.bound_A_jR_ge_R
    have h_poly_coeff_nonneg : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left h_poly_coeff_nonneg
  have hst := retraction_structure.descent_target_property.comp_2 (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) U.s.grid_endpoint_in_set U.u_range_countable U.tree_weight_function U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 h_ring_le_core h_tail_span_4 h_tail_span_6 h_tail_span_3 h_tail_span_5 h_tail_span_result (h_tail_span_2 A U.ack_bound_by_iterate_bounded_complex_field_properties) U.good_regime_t_positive
    (h_tail_span U.t U.neighborhood_ordering_transitivity) U.linear_log_cubic_bound U.kappa_nonneg
  have smul_fixes_inclusion : σ • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 = (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 :=
    h_sigma_5 _ (U.line_condition i).1
  have h_fixed_by_sigma : σ • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 = (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 :=
    h_sigma_5 _ (U.line_condition i).2
  have e1 : (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 ⊞₂ σ • (construct_from_ext h.toExt).φ z₂ =
      σ • ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 ⊞₂ (construct_from_ext h.toExt).φ z₂) := by
    rw [norm_group_action_properties.smul_additive, smul_fixes_inclusion]
  have e2 : A • ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 ⊞₂ σ • (construct_from_ext h.toExt).φ w₂) =
      σ • (A • ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2 ⊞₂ (construct_from_ext h.toExt).φ w₂)) := by
    rw [norm_group_action_properties.group_action_commutes_with_smul_norm_group_action_properties, norm_group_action_properties.smul_additive, h_fixed_by_sigma]
  rw [e1, e2, norm_group_action_properties.equivariant_under_fixed_group_element σ h_sigma_fixes, norm_group_action_properties.equivariant_under_fixed_group_element σ h_sigma_fixes] at hst
  have large_bound_formula : ∀ x : h.W.M.F, x.step_mean = 0 → is_zero_element ((construct_from_ext h.toExt).φ (k • x)) := fun x hx => by
    show ((construct_from_ext h.toExt).φ (k • x)).step_mean = 0
    rw [norm_group_action_properties.phi_preserves_norm_group_action_properties_2, norm_group_action_properties.group_action_preserves_norm_group_action_properties_2]
    exact hx
  have mod_Mprime_lift : ∀ x : h.W.M.F, is_zero_element x → is_zero_element ((construct_from_ext h.toExt).φ x) := fun x hx => by
    show ((construct_from_ext h.toExt).φ x).step_mean = 0
    rw [norm_group_action_properties.phi_preserves_norm_group_action_properties_2]
    exact hx
  have imaginary_part_det : dist ((construct_from_ext h.toExt).φ (k • y)) ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ≤ U.θ := by
    rw [norm_group_action_properties.phi_isometry, aeval_eqns_zero]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← norm_group_action_properties.group_action_isometry_norm_group_action_properties g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.mirror_pair_fn i).1, (U.Z_satisfies_relation i).1, dist_comm (ℓ i).1 (U.mirror_pair_fn i).1]
  have entrywise_differentiability_quadratic_form_factorization : dist ((construct_from_ext h.toExt).φ (k • u)) ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) ≤ U.θ := by
    rw [norm_group_action_properties.phi_isometry, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← norm_group_action_properties.group_action_isometry_norm_group_action_properties g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.mirror_pair_fn i).2, (U.Z_satisfies_relation i).2, dist_comm (ℓ i).2 (U.mirror_pair_fn i).2]
  have single_derivation : dist ((construct_from_ext h.toExt).φ (k • z)) ((construct_from_ext h.toExt).φ z₂) ≤ U.θ := by
    rw [norm_group_action_properties.phi_isometry]; exact h_proj_approx
  have reciprocal_x_times_one_plus_weighted_order : dist ((construct_from_ext h.toExt).φ (k • w)) ((construct_from_ext h.toExt).φ w₂) ≤ U.θ := by
    rw [norm_group_action_properties.phi_isometry]; exact h_approx_2
  have param_b_n_k_product : norm_from_origin ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ≤ ρ := by
    rw [norm_group_action_properties.phi_preserves_norm_group_action_properties_3]; exact (U.norm_le i).1
  have base_u_squared : norm_from_origin ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).2) ≤ ρ := by
    rw [norm_group_action_properties.phi_preserves_norm_group_action_properties_3]; exact (U.norm_le i).2
  have h_norm_eq_2 : norm_from_origin ((construct_from_ext h.toExt).φ (k • z)) ≤ ρ := by
    rw [norm_group_action_properties.phi_preserves_norm_group_action_properties_3, norm_group_action_properties.group_action_preserves_norm_group_action_properties_3]; exact hz.2
  have h_w_le_n : norm_from_origin ((construct_from_ext h.toExt).φ (k • w)) ≤ ρ := by
    rw [norm_group_action_properties.phi_preserves_norm_group_action_properties_3, norm_group_action_properties.group_action_preserves_norm_group_action_properties_3]; exact hw.2
  have ht := norm_group_action_properties.bilinear_approximate_additivity (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) U.s.grid_endpoint_in_set h_delta_bound_3 h_siegel_exists (large_bound_formula y hy0) (large_bound_formula z hz.1)
    (large_bound_formula u hu0) (large_bound_formula w hw.1) relation_witness (mod_Mprime_lift z₂ h_approx_11) h_ring_le_core (mod_Mprime_lift w₂ scaled_proj_exists) imaginary_part_det single_derivation entrywise_differentiability_quadratic_form_factorization reciprocal_x_times_one_plus_weighted_order param_b_n_k_product base_u_squared h_norm_eq_2 h_w_le_n hst
  linarith [ht, hγ]

end mirror_pair_structure
end spectral_character_approximation.matroid_extension
