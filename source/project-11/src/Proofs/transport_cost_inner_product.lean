module

public import Proofs.cone_partial_sum_bounds
import Proofs.lipschitz_step_function_bounds
import Proofs.row_update_invariants
import Proofs.signed_support_orthogonal
import Proofs.midpoint_distance_geometry
import Proofs.coupling_shift_invariance
import Proofs.idempotent_projection_submodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def transport_cost_probabilistic_independence_bounds (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def witt_congruence_pair (Ξ x y : M.F) : Prop := transport_cost_probabilistic_independence_bounds Ξ x y = 0
def difference_measure (x y : M.F) : Measure ℝ := (step_function_structure_entropy_decomposition_determinant.joint_step_measure x y).map fun q => q.1 - q.2

theorem quotient_dist_eq_when_additive (V u u' : M.F) (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := finite_strict_complete_distance.dist_invariant_under_V_translation h t
private theorem inner_preserved_by_isometry_probabilistic_independence_bounds {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.submodule_morphism M N} {u u' : M.F}
    (e : dist (d.to_module_map u) (d.to_module_map u') = dist u u') : inner_product_form (d.to_module_map u) (d.to_module_map u') = inner_product_form u u' := by
  rw [inner_product_form, inner_product_form, e, d.norm_preserved_under_partial_spectral_sum, d.norm_preserved_under_partial_spectral_sum]
private theorem inner_product_translation_rule {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.submodule_morphism M N} {V : M.F} {V' : N.F} (full_step_window_sub : finite_strict_complete_distance.isometric_submodule_morphism d V V')
    (u u' : M.F) (t : ℝ≥0) : inner_product_form (d.to_module_map u) (d.to_module_map (u' ⊞₂ t • V)) = inner_product_form (d.to_module_map u) (d.to_module_map u') + t * inner_product_form u V := by
  rw [full_step_window_sub.quotient_map_commutes_with_smul, full_step_window_sub.H_dominates_image.linear_additivity_under_row_update_invariant (full_step_window_sub.step_bound_transfer u') (full_step_window_sub.step_bound_transfer u), full_step_window_sub.up_n_eq_low_iff]
private theorem metric_inequality_bound (u V : M.F) (s : ℝ≥0) : inner_product_form (u ⊞₂ s • V) V = inner_product_form u V + s * norm_from_origin V ^ 2 := by
  obtain ⟨N, d, V', full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M V
  rw [← full_step_window_sub.up_n_eq_low_iff, dist_symm_normed_cone_structure, inner_product_translation_rule full_step_window_sub, dist_symm_normed_cone_structure, full_step_window_sub.up_n_eq_low_iff, inner_self_eq_norm_sq_normed_cone_structure_2]
private theorem inner_product_double_translation {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (s t : ℝ≥0) :
    inner_product_form (u ⊞₂ s • V) (u' ⊞₂ t • V) = inner_product_form u u' + t * inner_product_form u V + s * inner_product_form u' V + s * t * norm_from_origin V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M V
    refine (d.mirror_inner_product_nonpos _ _).trans_eq ?_
    rw [inner_product_translation_rule full_step_window_sub, dist_symm_normed_cone_structure, inner_product_translation_rule full_step_window_sub, dist_symm_normed_cone_structure, inner_preserved_by_isometry_probabilistic_independence_bounds (full_step_window_sub.quotient_dist_eq_when_additive h), metric_inequality_bound]
    ring
  · refine le_of_eq_of_le ?_ (adjoin_derivation_lift.equiv_addition_expansion u (s • V) u' (t • V))
    rw [bregman_smul_right, bregman_smul_left, smul_distance_invariant, inner_self_eq_norm_sq_normed_cone_structure_2, dist_symm_normed_cone_structure V u']
    ring
theorem translation_composition (V u u' : M.F) (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : norm_from_origin ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = norm_from_origin ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [norm_add_sq_x, inner_product_double_translation h, bregman_smul_right, norm_smul_normed_cone_structure, dist_symm_normed_cone_structure _ V, h, NNReal.coe_add]
    ring
  refine (midpoint_eq_of_diam_bound ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 sq).ge ?_).symm
  have h₁ := adjoin_derivation_lift.equiv_addition_expansion (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := adjoin_derivation_lift.equiv_addition_expansion (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := inner_add_le_right u u u'
  have h₄ := inner_add_le_right u' u u'
  rw [inner_self_eq_norm_sq_normed_cone_structure_2, dist_symm_normed_cone_structure _ (_ ⊞₂ _)] at h₃ h₄
  rw [dist_symm_normed_cone_structure u' u] at h₄
  rw [sq]
  simp only [norm_add_sq_x, bregman_smul_right, bregman_smul_left, inner_self_eq_norm_sq_normed_cone_structure_2, norm_smul_normed_cone_structure, dist_symm_normed_cone_structure _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem difference_measure_translation_invariance (V u u' : M.F) (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') :
    difference_measure (u ⊞₂ V) (u' ⊞₂ V) = difference_measure u u' := by
  obtain ⟨N, d, V', full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M V
  have law : ∀ x y : M.F, dist (d.to_module_map x) (d.to_module_map y) = dist x y → step_function_structure_entropy_decomposition_determinant.joint_step_measure x y = step_function_structure_entropy_decomposition_determinant.joint_step_measure (d.to_module_map x) (d.to_module_map y) :=
    fun x y e => (step_function_structure_entropy_decomposition_determinant.eq_when_dist_reversed _ _ _ (inner_preserved_by_isometry_probabilistic_independence_bounds e).le).symm
  have box : ∀ x, d.to_module_map (x ⊞₂ V) = d.to_module_map x ⊞₂ d.to_module_map V := fun x => d.smul_preserves_sup (full_step_window_sub.up_n_eq_low_iff x)
  have e : dist (d.to_module_map (u ⊞₂ V)) (d.to_module_map (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, full_step_window_sub.H_dominates_image.shift_isometry (full_step_window_sub.step_bound_transfer u) (full_step_window_sub.step_bound_transfer u'), full_step_window_sub.quotient_dist_eq_when_additive h, ← quotient_dist_eq_when_additive V u u' h 1, one_smul]
  rw [difference_measure, difference_measure, law _ _ e, law _ _ (full_step_window_sub.quotient_dist_eq_when_additive h), box, box]
  exact adjoin_derivation_lift.difference_map_invariant_under_shift full_step_window_sub.H_dominates_image (full_step_window_sub.step_bound_transfer u) (full_step_window_sub.step_bound_transfer u')
theorem translation_additivity (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  step_function_structure_entropy_decomposition_determinant.parallel_translation_additivity x V s t
theorem orthogonal_decomposition_properties_probabilistic_independence_bounds {𝒦 h_filtration : Set M.F} (cone_indep_bounds : cone_structure_probabilistic_independence_bounds 𝒦) (cone_indep_bounds_2 : cone_structure_probabilistic_independence_bounds h_filtration) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_filtration, inner_product_form x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration) (hy' : y' ∈ h_filtration) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨adjoin_derivation_lift.dist_sq_additivity cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy', adjoin_derivation_lift.inner_product_additivity_submodule_projection_idempotent cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy', adjoin_derivation_lift.product_swap_law cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy'⟩
private theorem weight_additivity_on_cone_combos (x x' : M.F) (a c : ℝ≥0) :
    inner_product_form x' (a • x ⊞₂ c • x) = inner_product_form x' (a • x) + inner_product_form x' (c • x) := by
  simp only [midpoint_smul_add, bregman_smul_right, NNReal.coe_add, add_mul]
private theorem cone_combination_merge (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [translation_composition x' _ _ (weight_additivity_on_cone_combos x x' a c), midpoint_smul_add]
theorem cone_span_is_submonoid (x x' : M.F) : convex_hull_like_set {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [smul_sup_x, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, cone_combination_merge x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [cone_combination_merge, inner_product_double_translation (weight_additivity_on_cone_combos x x' _ _), bregman_smul_left, bregman_smul_right, NNReal.coe_add]
    ring
theorem weight_vanishes_on_cone_of_zero_weight_elements {u x x' : M.F} (h : inner_product_form u x = 0) (h' : inner_product_form u x' = 0) (h'' : inner_product_form u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    inner_product_form u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ inner_product_form u (c • x ⊞₂ d • x') := fun c d => by
    simpa [bregman_smul_right, h, h'] using inner_add_le_right u (c • x) (d • x')
  have sum := inner_add_le_right u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [cone_combination_merge, add_comm b a, ← smul_sup_x, bregman_smul_right] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem parallel_busemann_eq {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.submodule_morphism M N} {Ξ : M.F} {h_dense_subspace : N.F} (h : finite_strict_complete_distance.isometric_submodule_morphism d Ξ h_dense_subspace) (x y : M.F) :
    transport_cost_probabilistic_independence_bounds Ξ x y = dist (d.to_module_map x) (d.to_module_map y) := (h.quotient_dist_as_infimum x y).symm
private theorem seminorm_le_shifted_distance (Ξ x y : M.F) (t : ℝ≥0) : transport_cost_probabilistic_independence_bounds Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem seminorm_as_limit_of_shifted_distances (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (transport_cost_probabilistic_independence_bounds Ξ x y)) :=
  tendsto_atTop_ciInf (dist_translation_antitone Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem seminorm_nonneg_probabilistic_independence_bounds (Ξ x y : M.F) : 0 ≤ transport_cost_probabilistic_independence_bounds Ξ x y := le_ciInf fun _ => dist_nonneg
theorem seminorm_le_dist (Ξ x y : M.F) : transport_cost_probabilistic_independence_bounds Ξ x y ≤ dist x y := by simpa using seminorm_le_shifted_distance Ξ x y 0
theorem seminorm_symmetric_probabilistic_independence_bounds (Ξ x y : M.F) : transport_cost_probabilistic_independence_bounds Ξ x y = transport_cost_probabilistic_independence_bounds Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem seminorm_triangle_inequality_probabilistic_independence_bounds (Ξ x y z : M.F) : transport_cost_probabilistic_independence_bounds Ξ x z ≤ transport_cost_probabilistic_independence_bounds Ξ x y + transport_cost_probabilistic_independence_bounds Ξ y z := by
  obtain ⟨N, d, h_dense_subspace, full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M Ξ
  simp only [parallel_busemann_eq full_step_window_sub, dist_triangle]
theorem seminorm_homogeneous (Ξ x y : M.F) (c : ℝ≥0) : transport_cost_probabilistic_independence_bounds Ξ (c • x) (c • y) = c * transport_cost_probabilistic_independence_bounds Ξ x y := by
  obtain ⟨N, d, h_dense_subspace, full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M Ξ
  simp only [parallel_busemann_eq full_step_window_sub, d.group_action_smul_linear, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
theorem shifted_equality_implies_parallel {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : witt_congruence_pair Ξ x y :=
  le_antisymm ((seminorm_le_shifted_distance Ξ x y t).trans_eq (dist_eq_zero.2 h)) (seminorm_nonneg_probabilistic_independence_bounds Ξ x y)
private theorem parallel_iff_isometry_identifies {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.submodule_morphism M N} {Ξ : M.F} {h_dense_subspace : N.F} (full_step_window_sub : finite_strict_complete_distance.isometric_submodule_morphism d Ξ h_dense_subspace)
    {x y : M.F} : witt_congruence_pair Ξ x y ↔ d.to_module_map x = d.to_module_map y := by rw [witt_congruence_pair, parallel_busemann_eq full_step_window_sub, dist_eq_zero]
theorem witt_congruence_pair.C_measure_equals {Ξ x y : M.F} (h : witt_congruence_pair Ξ x y) : x.C_measure_equals = y.C_measure_equals ∧ norm_from_origin x = norm_from_origin y ∧ inner_product_form Ξ x = inner_product_form Ξ y := by
  obtain ⟨N, d, h_dense_subspace, full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M Ξ
  have e := (parallel_iff_isometry_identifies full_step_window_sub).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.field_preserved_under_projection_spectral_projection_determinant_2, e, d.field_preserved_under_projection_spectral_projection_determinant_2]
  · rw [← d.norm_preserved_under_partial_spectral_sum, e, d.norm_preserved_under_partial_spectral_sum]
  · rw [dist_symm_normed_cone_structure, ← full_step_window_sub.up_n_eq_low_iff, e, full_step_window_sub.up_n_eq_low_iff, dist_symm_normed_cone_structure]
theorem zero_direction_parallel_iff_eq {x y : M.F} : witt_congruence_pair 0 x y ↔ x = y := by simp [witt_congruence_pair, transport_cost_probabilistic_independence_bounds]
section common_fixed_set
variable {Ξ h_dense_subspace : M.F} (h_stabilizer_3 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace)
include h_stabilizer_3
theorem dist_eq_metric_on_base {y y' : M.F} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y) (hy' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y') : transport_cost_probabilistic_independence_bounds Ξ y y' = dist y y' := by
  simp only [transport_cost_probabilistic_independence_bounds, (h_stabilizer_3.smul _).shift_isometry (h_stabilizer_3.mirror_smul_pair hy _) (h_stabilizer_3.mirror_smul_pair hy' _), ciInf_const]
private theorem isometry_preserves_metric {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.submodule_morphism M N} {V' : N.F} (full_step_window_sub : finite_strict_complete_distance.isometric_submodule_morphism d Ξ V') {y y' : M.F}
    (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y) (hy' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y') : inner_product_form (d.to_module_map y) (d.to_module_map y') = inner_product_form y y' :=
  inner_preserved_by_isometry_probabilistic_independence_bounds ((parallel_busemann_eq full_step_window_sub y y').symm.trans (dist_eq_metric_on_base h_stabilizer_3 hy hy'))
theorem triangle_inequality_with_weight {x y u : M.F} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y) (hu : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace u) :
    inner_product_form x u ≤ inner_product_form y u + transport_cost_probabilistic_independence_bounds Ξ x y * norm_from_origin u := by
  obtain ⟨N, d, V', full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M Ξ
  have realized_L_lipschitz := bregman_one_sided_lipschitz (d.to_module_map u) (d.to_module_map x) (d.to_module_map y)
  rw [isometry_preserves_metric h_stabilizer_3 full_step_window_sub hu hy, d.norm_preserved_under_partial_spectral_sum, ← parallel_busemann_eq full_step_window_sub, dist_symm_normed_cone_structure u y] at realized_L_lipschitz
  linarith [d.mirror_inner_product_nonpos u x, dist_symm_normed_cone_structure u x]
theorem approximate_congruence_biconditional {x x' y y' : M.F} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y) (hy' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y') (h : witt_congruence_pair Ξ x y) (h' : witt_congruence_pair Ξ x' y') :
    inner_product_form x x' ≤ inner_product_form y y' ∧ (inner_product_form y y' ≤ inner_product_form x x' → witt_congruence_pair Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M Ξ
  rw [parallel_iff_isometry_identifies full_step_window_sub] at h h' ⊢
  have eval_with_bound := isometry_preserves_metric h_stabilizer_3 full_step_window_sub hy hy'
  have e : inner_product_form (d.to_module_map x) (d.to_module_map x') = inner_product_form y y' := by rw [h, h', eval_with_bound]
  refine ⟨(d.mirror_inner_product_nonpos x x').trans_eq e, fun le => ?_⟩
  rw [d.smul_preserves_sup (le_antisymm (e.trans_le le) (d.mirror_inner_product_nonpos x x')), d.smul_preserves_sup eval_with_bound, h, h']
theorem partial_sum_metric_bound {x y : ℕ → M.F} (hy : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace (y i)) (h : ∀ i, witt_congruence_pair Ξ (x i) (y i)) (N : ℕ) :
    norm_from_origin (map_stab x N) ^ 2 + transport_cost_probabilistic_independence_bounds Ξ (map_stab x N) (map_stab y N) ^ 2 ≤ norm_from_origin (map_stab y N) ^ 2 := by
  obtain ⟨N', d, V', full_step_window_sub⟩ := finite_strict_complete_distance.exists_quotient_by_direction M Ξ
  have e : ∀ i, d.to_module_map (x i) = d.to_module_map (y i) := fun i => (parallel_iff_isometry_identifies full_step_window_sub).1 (h i)
  have map : d.to_module_map (map_stab y N) = map_stab (fun i => d.to_module_map (y i)) N :=
    isometry_commutes_with_iterated_op h_stabilizer_3.mirror_set_is_sublattice (fun u hu u' hu' => (parallel_busemann_eq full_step_window_sub u u').symm.trans (dist_eq_metric_on_base h_stabilizer_3 hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := weighted_centroid_distance_inequality (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.to_module_map (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.to_module_map (map_stab x N))
  have realized_L_lipschitz : ∑ i ∈ Finset.range (N + 1), dist (d.to_module_map (map_stab x N)) (d.to_module_map (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (map_stab x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← parallel_busemann_eq full_step_window_sub]
    exact pow_le_pow_left₀ (seminorm_nonneg_probabilistic_independence_bounds _ _ _) (seminorm_le_dist _ _ _) 2
  have hx := (barycenter_inequalities x N).2.1
  have hy' := (barycenter_inequalities (fun i => d.to_module_map (y i)) N).2.1
  simp only [← e, d.norm_preserved_under_partial_spectral_sum] at hy'
  simp only [e] at hy'
  rw [← map_stab, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← parallel_busemann_eq full_step_window_sub,
    d.norm_preserved_under_partial_spectral_sum] at var
  linarith [div_le_div_of_nonneg_right realized_L_lipschitz pos.le]
end common_fixed_set
theorem approximation_preserved_under_shift {Ξ V V₁ V₂ x x' : M.F} (h : witt_congruence_pair Ξ x x') (o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V₁) (o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V₂)
    (k₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels V V₁ x) (k₁' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels V V₁ Ξ) (k₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels V V₂ x') (k₂' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels V V₂ Ξ) :
    witt_congruence_pair (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (seminorm_le_shifted_distance _ x x' t).trans ?_) h) (seminorm_nonneg_probabilistic_independence_bounds _ _ _)
  rw [smul_sup_x, ← (o₁.smul t).add_assoc_under_relation (o₁.mirror_smul_pair k₁ t) (o₁.mirror_smul_pair (o₁.mirror_smul_x k₁' t) t),
    ← (o₂.smul t).add_assoc_under_relation (o₂.mirror_smul_pair k₂ t) (o₂.mirror_smul_pair (o₂.mirror_smul_x k₂' t) t)]
  simpa using shift_isometry (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem rank_independent_of_choice {a b b' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b (x i) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b' (x i))
    (hy : ∀ k, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b (y k) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    finite_strict_complete_distance.log_cubed_bound (M := M) ((⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    finite_strict_complete_distance.log_cubed_bound (M := M) ((⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  adjoin_derivation_lift.rank_independent_of_choice h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end entropy_decomposition_determinant.probabilistic_independence_bounds
