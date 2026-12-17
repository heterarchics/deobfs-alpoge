module

public import Proofs.bounded_admissible_set
public import Proofs.descent_convergence_norm
public import Proofs.equivariant_lattice_pairing
public import Proofs.rat_integral_functional
public import Proofs.normed_cone_structure
public import Proofs.ball_truncation_lattice
public import Proofs.equivariant_matroid_action
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

namespace norm_group_action_and_isometry_properties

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

end section_context_3

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem smul_additive (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact h.W.action_preserves_addition_admissible_group_action g x y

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

theorem smul_proj_commutes_norm_group_action_and_isometry_properties (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) : g • x.is_rat_of = (g • x).is_rat_of := by
  simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [h.W.commutes_with_group_action, h.W.invariant_under_group_action_admissible_group_action_2]

theorem smul_sub_action_commutes (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : h.W.M.Sub Unit) :
    g • step_function_structure_entropy_decomposition_determinant.of_submodule S = step_function_structure_entropy_decomposition_determinant.of_submodule ((h.W.act.hom g).app Unit S) := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact isometry_commutes_with_inclusion (h.W.act.hom g) (h.W.log_bound_invariant g Unit) S

theorem smul_step_proj_commutes (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : h.W.M.F) (a : ℝ) :
    g • (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)).is_rat_of = (step_function_structure_entropy_decomposition_determinant.of_submodule ((g • x).step a)).is_rat_of := by
  rw [smul_proj_commutes_norm_group_action_and_isometry_properties, smul_sub_action_commutes, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def _ g x, h.W.step_commutes_with_group_action_admissible_group_action]

theorem step_preserves_condition_J {J : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x) (a : ℝ) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)).is_rat_of := by
  intro g I' hg hd
  rw [smul_step_proj_commutes, hx g I' hg hd]

theorem sub_proj_bound_half (S : h.W.M.Sub Unit) : norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule S).is_rat_of ≤ 1 / 2 := by
  have hm : top_val (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (step_function_structure_entropy_decomposition_determinant.of_submodule S)
  have e2 : norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule S) ^ 2 = (step_function_structure_entropy_decomposition_determinant.of_submodule S).step_mean := by rw [step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val]
  have h0 := norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.of_submodule S).is_rat_of
  nlinarith [sq_nonneg ((step_function_structure_entropy_decomposition_determinant.of_submodule S).step_mean - 1 / 2)]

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

theorem bilinear_proj_eq (s : galois_descent_data_galois_descent_heights h p) (X : h.W.M.F) : s.constructed_extension_data.base_point X = s.constructed_extension_data.base_point X.is_rat_of := by
  have hm : top_val (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.constructed_extension_data.pair_equiv_fin_mul.step_function_map X.is_rat_of = s.constructed_extension_data.pair_equiv_fin_mul.step_function_map X.is_rat_of.is_rat_of
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm]

end Block

end norm_group_action_and_isometry_properties

namespace potential_path_bilinear_bound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem nat_cast_shift (U : mirror_pair_structure h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → ∀ z v : h.W.M.F, choice_admissibility h.toExt ρ z →
      approximable_by_cones h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.constructed_extension_data.b (y ⊞₂ z) (U.s.constructed_extension_data.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (v.step a))) ≤
          U.s.constructed_extension_data.b z (U.s.constructed_extension_data.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (v.step a))) + c := by
  intro y u h_y_le_u_sq z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_y_le_u_sq
  obtain ⟨k, I, J, left_kernel_of_one_minus_eps, -, hA, hB⟩ := exists_power_r_divisors h.toExt hap g⁻¹ U.I₀
  obtain ⟨aeval_eqns_zero, -⟩ := hA y (by simp)
  have h_k_lt_z : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • z) := hB z (by simp)
  have hkv : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (k • v) := hB v (by simp)
  have hm : top_val (h.W.M.Sub Unit) = 1 := h.W.mass
  have h_delta_bound_3 : 0 ≤ ρ := by linarith
  have h_siegel_exists : 0 ≤ U.θ := U.h_theta_pos.le
  have h_aeval_eq_5 : ∀ Y X : h.W.M.F,
      U.s.constructed_extension_data.b (k • Y) (U.s.constructed_extension_data.base_point (k • X)) = U.s.constructed_extension_data.b Y (U.s.constructed_extension_data.base_point X) := fun Y X => by
    rw [spectral_character_approximation.dense_embedding_data.equivariant_linear_map, spectral_character_approximation.dense_embedding_data.S_b_invariant]
  rw [norm_group_action_and_isometry_properties.bilinear_proj_eq U.s (step_function_structure_entropy_decomposition_determinant.of_submodule (v.step a)), ← h_aeval_eq_5 (y ⊞₂ z), ← h_aeval_eq_5 z,
    norm_group_action_and_isometry_properties.smul_additive, norm_group_action_and_isometry_properties.smul_step_proj_commutes, norm_group_action_and_isometry_properties.bilinear_form_compatibility_norm_group_action_properties,
    norm_group_action_and_isometry_properties.bilinear_form_compatibility_norm_group_action_properties, norm_group_action_and_isometry_properties.phi_additive_norm_group_action_properties]
  have coordinate_satisfies_H : (k • z).step_mean = 0 := by rw [norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_2]; exact hz.1
  have lift_p_exists : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of := norm_group_action_and_isometry_properties.step_preserves_condition_J hkv a
  have power_of_two_bound_approximation_framework : (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of.step_mean = 0 := step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm _
  have h_w_le_n : norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of ≤ 1 / 2 := norm_group_action_and_isometry_properties.sub_proj_bound_half _
  obtain ⟨z₂, h_approx_11, approx_projection, h_proj_remainder, h_proj_approx⟩ := approximation_within_epsilon h.toExt coordinate_satisfies_H h_k_lt_z U.h_theta_pos
  obtain ⟨w₂, scaled_proj_exists, h_approx_projection_3, scaled_proj_witness, h_approx_2⟩ := approximation_within_epsilon h.toExt power_of_two_bound_approximation_framework lift_p_exists U.h_theta_pos
  obtain ⟨J₀, hJ₀⟩ := norm_group_action_and_isometry_properties.finite_union_of U.s.node_field_element
    (fun z hz => (U.s.tail_span z hz).imp fun _ hI => hI.2)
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
      rw [norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_2, norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_2]
      exact hxc
    have bounded_function_finset : step_function_threshold_probabilistic_independence_bounds (σ • (construct_from_ext h.toExt).φ x) a := by
      refine norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_4 σ ?_
      rw [gj_nonneg x hxJ]
      exact norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_4 capped_dyadic_ratio ha
    have iterate_99 : norm_from_origin (σ • (construct_from_ext h.toExt).φ x) ≤ ρ + U.θ := by
      rw [norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_3, norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_3]
      exact hxn
    refine ⟨tau_to_symplectic, ⟨a, bounded_function_finset⟩, iterate_99, fun c hc => ⟨retraction_structure.scalar_mul_preserves_regular tau_to_symplectic c, ⟨c * a, bounded_function_finset.smul c⟩, ?_, h_approx_field,
      h_integrable_15, norm_group_action_and_isometry_properties.scaling_preserves_norm_group_action_properties (half_kj_le_sig x hxJ) c⟩⟩
    rw [normed_smul_metric_space.norm_smul_nnreal]
    exact (mul_le_mul_of_nonneg_left iterate_99 c.2).trans hc
  have norm_from_origin_bound : norm_from_origin z₂ ≤ ρ + U.θ := by
    linarith [norm_group_action_and_isometry_properties.norm_triangle_ineq_norm_group_action_properties z₂ (k • z), norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_3 k z, hz.2,
      dist_comm z₂ (k • z)]
  have norm_bound_ineq : norm_from_origin w₂ ≤ ρ + U.θ := by
    linarith [norm_group_action_and_isometry_properties.norm_triangle_ineq_norm_group_action_properties w₂ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of,
      dist_comm w₂ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of]
  obtain ⟨h_tail_span_4, h_tail_span_6, h_tail_span_3, h_tail_span⟩ := tail_span z₂ h_proj_remainder h_approx_11 approx_projection norm_from_origin_bound
  obtain ⟨h_tail_span_5, -, h_tail_span_result, h_tail_span_2⟩ := tail_span w₂ scaled_proj_witness scaled_proj_exists h_approx_projection_3 norm_bound_ineq
  have house_one_le_one_house_function_and_theta_polynomials : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.bound_A_jR_ge_R
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.ack_bound_by_iterate_bounded_complex_field_properties]
  have hp : ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.well_typed_assignment := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := retraction_structure.descent_target_property.comp_2 (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) U.s.grid_endpoint_in_set U.u_range_countable U.tree_weight_function U.adm
    (ρ := ρ + U.θ) hp step_function_structure_entropy_decomposition_determinant.F_map_mean_zero h_tail_span_4 h_tail_span_6 h_tail_span_3 h_tail_span_5 h_tail_span_result (h_tail_span_2 1 house_one_le_one_house_function_and_theta_polynomials) U.good_regime_t_positive
    (h_tail_span U.t U.neighborhood_ordering_transitivity) U.linear_log_cubic_bound U.kappa_nonneg
  have r_nonneg : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.def_height_bounds_and_constructions_3 := by
    rw [one_smul]; exact (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R_zero_iff _ U.s.grid_endpoint_in_set
  have hg0 : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).defect_term U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) U.s.def_height_bounds_and_constructions_3 = 0 := by
    unfold retraction_structure.defect_term; ring
  rw [r_nonneg, hg0, one_smul, midpoint_zero_left, NNReal.coe_one, one_mul] at hst
  have smul_fixes_inclusion : σ • (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 = (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 :=
    h_sigma_5 _ (U.line_condition i).1
  have e1 : (construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 ⊞₂ σ • (construct_from_ext h.toExt).φ z₂ =
      σ • ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1 ⊞₂ (construct_from_ext h.toExt).φ z₂) := by
    rw [norm_group_action_and_isometry_properties.smul_additive, smul_fixes_inclusion]
  rw [e1, norm_group_action_and_isometry_properties.equivariant_under_fixed_group_element σ h_sigma_fixes, norm_group_action_and_isometry_properties.equivariant_under_fixed_group_element σ h_sigma_fixes] at hst

  have h_lambda_in_set : U.s.def_height_bounds_and_constructions_3 ∈ (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).Z := (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).cartan_matrix_subset U.s.grid_endpoint_in_set
  have h_good_subset_add : ∀ {x x' : h.W.M.F}, is_zero_element x → is_zero_element x' → is_zero_element (x ⊞₂ x') := fun hx hx' => by
    unfold is_zero_element at *
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx, hx', add_zero]
  have homogeneous_dynamical_system : ∀ {x : h.W.M.F}, x.step_mean = 0 → is_zero_element ((construct_from_ext h.toExt).φ x) := fun hx => by
    show ((construct_from_ext h.toExt).φ _).step_mean = 0
    rw [norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_2]; exact hx
  have h_good_subset_3 : is_zero_element ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) := (U.tree_weight_function.1 _ (U.mem i).1).1
  have h_good_subset_4 : is_zero_element ((construct_from_ext h.toExt).φ (k • y)) := homogeneous_dynamical_system (by rw [norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_2]; exact hy0)
  have good_subset_cond_2 : is_zero_element ((construct_from_ext h.toExt).φ (k • z)) := homogeneous_dynamical_system coordinate_satisfies_H
  have h_good_subset_5 : is_zero_element ((construct_from_ext h.toExt).φ z₂) := homogeneous_dynamical_system h_approx_11
  have h_good_subset_cond_2 : is_zero_element ((construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of) := homogeneous_dynamical_system power_of_two_bound_approximation_framework
  have h_good_subset_cond : is_zero_element ((construct_from_ext h.toExt).φ w₂) := homogeneous_dynamical_system scaled_proj_exists
  have hM := (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).mem_z _ U.s.grid_endpoint_in_set _ h_good_subset_cond_2
  have hM₂ := (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).mem_z _ U.s.grid_endpoint_in_set _ h_good_subset_cond
  have matrix_fderiv : dist ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3
      ((construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of)) U.s.def_height_bounds_and_constructions_3 ≤ 1 / 2 := by
    rw [(field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).dist_eq_norm_2 _ U.s.grid_endpoint_in_set _ h_good_subset_cond_2, norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_3]
    exact h_w_le_n
  have busemann_dist_bound : dist ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ w₂)) U.s.def_height_bounds_and_constructions_3 ≤
      1 / 2 + U.θ := by
    rw [(field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).dist_eq_norm_2 _ U.s.grid_endpoint_in_set _ h_good_subset_cond, norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_3]
    linarith [norm_group_action_and_isometry_properties.norm_triangle_ineq_norm_group_action_properties w₂ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of,
      dist_comm w₂ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of]
  have h_rescaled : dist ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3
      ((construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule ((k • v).step a)).is_rat_of))
      ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 ((construct_from_ext h.toExt).φ w₂)) ≤ U.θ :=
    ((field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).retraction_lipschitz_2 _ U.s.grid_endpoint_in_set _ _ h_good_subset_cond_2 h_good_subset_cond).trans
      (by rw [norm_group_action_and_isometry_properties.phi_isometry]; exact h_approx_2)
  have imaginary_part_det : dist ((construct_from_ext h.toExt).φ (k • y)) ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ≤ U.θ := by
    rw [norm_group_action_and_isometry_properties.phi_isometry, aeval_eqns_zero, ← norm_group_action_and_isometry_properties.group_action_isometry_norm_group_action_properties g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.mirror_pair_fn i).1) = dist (U.mirror_pair_fn i).1 (ℓ i).1 := by
      rw [norm_group_action_and_isometry_properties.group_action_isometry_norm_group_action_properties, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.mirror_pair_fn i).1), (U.Z_satisfies_relation i).1]
  have single_derivation : dist ((construct_from_ext h.toExt).φ (k • z)) ((construct_from_ext h.toExt).φ z₂) ≤ U.θ :=
    (norm_group_action_and_isometry_properties.phi_isometry _ _).trans_le h_proj_approx
  have h_norm_le_rho : norm_from_origin ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ≤ ρ := by
    rw [norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_3]; exact (U.norm_le i).1
  have norm_le_rho_2 : norm_from_origin ((construct_from_ext h.toExt).φ (k • z)) ≤ ρ := by
    rw [norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_3, norm_group_action_and_isometry_properties.group_action_preserves_norm_group_action_properties_3]; exact hz.2
  have norm_bound_16 : norm_from_origin ((construct_from_ext h.toExt).φ z₂) ≤ ρ + U.θ := (norm_group_action_and_isometry_properties.phi_preserves_norm_group_action_properties_3 _).trans_le norm_from_origin_bound
  have property_B_monotone_in_R := (norm_group_action_and_isometry_properties.bilinear_lipschitz_y (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) h_lambda_in_set hM (h_good_subset_add h_good_subset_4 good_subset_cond_2)
    (h_good_subset_add h_good_subset_3 h_good_subset_5)).trans (mul_le_mul ((op_lipschitz _ _ _ _).trans (add_le_add imaginary_part_det single_derivation)) matrix_fderiv
      dist_nonneg (by linarith))
  have eval_sum_poly := (norm_group_action_and_isometry_properties.bilinear_lipschitz_m (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) (n := U.s.def_height_bounds_and_constructions_3) hM hM₂
    (h_good_subset_add h_good_subset_3 h_good_subset_5)).trans (mul_le_mul ((norm_group_action_and_isometry_properties.norm_subadditive_norm_group_action_properties _ _).trans (add_le_add h_norm_le_rho norm_bound_16))
      h_rescaled dist_nonneg (by linarith))
  have sc := (norm_group_action_and_isometry_properties.bilinear_lipschitz_y (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) h_lambda_in_set hM₂ h_good_subset_5 good_subset_cond_2).trans
    (mul_le_mul ((dist_comm _ _).le.trans single_derivation) busemann_dist_bound dist_nonneg h_siegel_exists)
  have sd := (norm_group_action_and_isometry_properties.bilinear_lipschitz_m (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) (n := U.s.def_height_bounds_and_constructions_3) hM₂ hM
    good_subset_cond_2).trans (mul_le_mul norm_le_rho_2 ((dist_comm _ _).le.trans h_rescaled) dist_nonneg h_delta_bound_3)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg h_siegel_exists h_delta_bound_3, mul_nonneg h_siegel_exists h_siegel_exists]
  linarith [(abs_le.1 property_B_monotone_in_R).1, (abs_le.1 property_B_monotone_in_R).2, (abs_le.1 eval_sum_poly).1, (abs_le.1 eval_sum_poly).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end potential_path_bilinear_bound
end spectral_character_approximation.matroid_extension
