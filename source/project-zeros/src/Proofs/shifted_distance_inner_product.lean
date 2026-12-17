module

public import Proofs.convex_cone_partial_sums
import Proofs.monotone_translation_bounds
import Proofs.row_update_invariants
import Proofs.signed_support_pairing_inverse
import Proofs.midpoint_distance_bounds
import Proofs.orthogonal_pair_lattice_shift
import Proofs.submodule_projection_idempotent

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def shifted_distance_infimum (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)

def corner_distance_structure (Ξ x y : M.F) : Prop := shifted_distance_infimum Ξ x y = 0

def difference_measure (x y : M.F) : Measure ℝ := (step_function_structure_entropy_decomposition_determinant.joint_step_measure x y).map fun q => q.1 - q.2

private lemma inner_op_smul (V x : M.F) (s : ℝ≥0) : inner_product_form V (x ⊞₂ s • V) = inner_product_form V x + s * norm_from_origin V ^ 2 := by
  have e := congrArg (fun z => norm_from_origin z ^ 2) (step_function_structure_entropy_decomposition_determinant.scalar_translation_compose x V s 1)
  simp only [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, mul_pow] at e
  push_cast at e
  nlinarith [inner_symm_normed_cone_structure V x, inner_symm_normed_cone_structure V (x ⊞₂ s • V)]

private lemma inner_add_smul_left (x x' : M.F) (a c : ℝ≥0) :
    inner_product_form x' (a • x ⊞₂ c • x) = inner_product_form x' (a • x) + inner_product_form x' (c • x) := by
  rw [op_smul_add, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]; push_cast; ring

private lemma isometry_preserves_dist_and_inner {Ξ h_dense_subspace : M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace) {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.chain_transfer_class M N}
    {V : N.F} (to_onnf_abbrev : finite_strict_complete_distance.asymptotic_cone_structure d Ξ V) {y y' : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y)
    (hy' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y') :
    dist (d.to_module_map y) (d.to_module_map y') = dist y y' ∧ inner_product_form (d.to_module_map y) (d.to_module_map y') = inner_product_form y y' := by
  have hr := to_onnf_abbrev.embedding_isometry_additive (h_stabilizer_36.weight_self_box_sum hy hy')
  refine ⟨hr, ?_⟩
  have h1 := dist_sq_expansion_normed_cone_structure (d.to_module_map y) (d.to_module_map y')
  have h2 := dist_sq_expansion_normed_cone_structure y y'
  rw [d.determinant_preserves_norm, d.determinant_preserves_norm, hr] at h1
  linarith

private lemma inner_add_smul_swap {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (t : ℝ≥0) :
    inner_product_form u (u' ⊞₂ t • V) = inner_product_form u u' + t * inner_product_form u V := by
  have ht : inner_product_form (t • V) (u ⊞₂ u') = inner_product_form (t • V) u + inner_product_form (t • V) u' := by simp [inner_smul_left_nnreal, h]; ring
  have hd := adjoin_derivation_lift.parallelogram_inequality_with_equal_distances
    (by rw [adjoin_derivation_lift.mid_commutes_with_translation ht]; exact dist_op_right _ _)
    (by rw [dist_comm]; exact dist_op_right u' (t • V)) (dist_op_right u (t • V))
  rw [dist_sq_expansion_normed_cone_structure u u', dist_sq_expansion_normed_cone_structure u (u' ⊞₂ t • V), dist_sq_expansion_normed_cone_structure u' (u ⊞₂ t • V),
    norm_sq_expansion, norm_sq_expansion] at hd
  linarith [additive_pairing u u' (t • V), additive_pairing u' u (t • V), inner_symm_normed_cone_structure u' u, inner_smul_right_normed_cone_structure t u V]

private lemma add_smul_assoc {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : inner_product_form u (u' ⊞₂ t • V) = inner_product_form u u' + inner_product_form u (t • V) := by
    rw [inner_add_smul_swap h t, inner_smul_right_normed_cone_structure]
  have hT : inner_product_form (u ⊞₂ u') (t • V) = inner_product_form u (t • V) + inner_product_form u' (t • V) := by
    rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure _ V, h, inner_symm_normed_cone_structure V u, inner_symm_normed_cone_structure V u']
    ring
  have n1 := norm_sq_expansion (u ⊞₂ u') (t • V)
  have composite_ceil := norm_sq_expansion u (u' ⊞₂ t • V)
  have hw : norm_from_origin ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = norm_from_origin (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [norm_sq_expansion u u', norm_sq_expansion u' (t • V)]
  refine op_characterization ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [additive_pairing u (u ⊞₂ u') (t • V), additive_pairing u u u', additive_pairing (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    additive_pairing (u' ⊞₂ t • V) u u', additive_pairing u' u' (t • V), additive_pairing (t • V) u' (t • V), norm_sq_eq_sq_norm u,
    inner_symm_normed_cone_structure ((u ⊞₂ u') ⊞₂ t • V) u, inner_symm_normed_cone_structure ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    inner_symm_normed_cone_structure (u' ⊞₂ t • V) u, inner_symm_normed_cone_structure (u' ⊞₂ t • V) u', inner_symm_normed_cone_structure (u' ⊞₂ t • V) (t • V),
    inner_symm_normed_cone_structure (t • V) u', norm_sq_eq_sq_norm u', norm_sq_eq_sq_norm (t • V), norm_sq_expansion u u', norm_sq_expansion u' (t • V)]

private lemma inner_add_add_smul {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (t : ℝ≥0) :
    inner_product_form V (u ⊞₂ (u' ⊞₂ t • V)) = inner_product_form V u + inner_product_form V (u' ⊞₂ t • V) := by
  rw [← add_smul_assoc h t, inner_op_smul, inner_op_smul, h]; ring

private lemma add_smul_combine_private {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : inner_product_form V (u' ⊞₂ u) = inner_product_form V u' + inner_product_form V u := by rw [op_commutativity, h, add_comm]
  have h'' : inner_product_form V ((u ⊞₂ s • V) ⊞₂ u') = inner_product_form V (u ⊞₂ s • V) + inner_product_form V u' := by
    rw [op_commutativity, add_comm]; exact inner_add_add_smul h' s
  rw [← add_smul_assoc h'' t, op_commutativity (u ⊞₂ s • V) u', ← add_smul_assoc h' s,
    op_commutativity u' u, step_function_structure_entropy_decomposition_determinant.scalar_translation_compose]

private lemma inner_add_smul_expansion {V u u' : M.F} (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (s t : ℝ≥0) :
    inner_product_form (u ⊞₂ s • V) (u' ⊞₂ t • V) = inner_product_form u u' + t * inner_product_form u V + s * inner_product_form u' V + s * t * norm_from_origin V ^ 2 := by
  have hy : inner_product_form V ((u' ⊞₂ t • V) ⊞₂ u) = inner_product_form V (u' ⊞₂ t • V) + inner_product_form V u := by
    rw [op_commutativity, add_comm, inner_add_add_smul h]
  rw [inner_symm_normed_cone_structure, inner_add_smul_swap hy s, inner_symm_normed_cone_structure _ u, inner_add_smul_swap h t,
    inner_symm_normed_cone_structure (u' ⊞₂ t • V) V, inner_op_smul V u' t, inner_symm_normed_cone_structure V u']
  ring

private lemma add_linear_combination (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [add_smul_combine_private (inner_add_smul_left x x' a c), op_smul_add]

private lemma step_function_submodularity_inequality (x x' : M.F) (a b c d : ℝ≥0) : inner_product_form (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * norm_from_origin x ^ 2 + (a * d + b * c) * inner_product_form x x' + b * d * norm_from_origin x' ^ 2 := by
  rw [inner_add_smul_expansion (inner_add_smul_left x x' a c), smul_invariant_dist, inner_smul_left_nnreal, inner_smul_left_nnreal, norm_sq_eq_sq_norm]; ring

theorem embedding_isometry_additive (V u u' : M.F) (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := finite_strict_complete_distance.dist_invariant_under_translation_matroid_filtration_valuation h t

theorem add_smul_combine (V u u' : M.F) (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := add_smul_combine_private h s t

theorem dist_invariant_under_unit_translation (V u u' : M.F) (h : inner_product_form V (u ⊞₂ u') = inner_product_form V u + inner_product_form V u') :
    difference_measure (u ⊞₂ V) (u' ⊞₂ V) = difference_measure u u' := by
  obtain ⟨N, d, V', hg⟩ := finite_strict_complete_distance.approximation_embedding_existence M V
  have key {x y : M.F} (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) :
      step_function_structure_entropy_decomposition_determinant.joint_step_measure (d.to_module_map x) (d.to_module_map y) = step_function_structure_entropy_decomposition_determinant.joint_step_measure x y := by
    refine step_function_structure_entropy_decomposition_determinant.norm_le_implies_eq _ _ _ (le_of_eq ?_)
    change inner_product_form (d.to_module_map x) (d.to_module_map y) = inner_product_form x y
    simp only [inner_product_form, finite_strict_complete_distance.chain_transfer_class.determinant_preserves_norm, hg.embedding_isometry_additive e]
  have e2 : inner_product_form V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      inner_product_form V (u ⊞₂ (1 : ℝ≥0) • V) + inner_product_form V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [add_smul_combine_private h, inner_op_smul, inner_op_smul,
      inner_op_smul, h]; push_cast; ring
  unfold difference_measure
  rw [← one_smul ℝ≥0 V, ← key e2, hg.distribution_additive_scaling, hg.distribution_additive_scaling, one_smul,
    adjoin_derivation_lift.pair_diff_invariant_under_shift hg.top_relation (hg.transitive_via u) (hg.transitive_via u'), key h]

theorem add_smul_iterate (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  step_function_structure_entropy_decomposition_determinant.scalar_translation_compose x V s t

theorem orthogonal_decomposition_pythagorean {𝒦 h_filtration_4 : Set M.F} (cone_indep_bounds : convex_cone_with_addition 𝒦) (cone_indep_bounds_2 : convex_cone_with_addition h_filtration_4)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ h_filtration_4, inner_product_form x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_filtration_4) (hy' : y' ∈ h_filtration_4) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    inner_product_form (x ⊞₂ y) (x' ⊞₂ y') = inner_product_form x x' + inner_product_form y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨adjoin_derivation_lift.dist_squared_exact_product cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy', adjoin_derivation_lift.weight_additive_on_product cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy',
    adjoin_derivation_lift.product_operation_commutativity cone_indep_bounds cone_indep_bounds_2 h hx hx' hy hy'⟩

theorem convex_hull_of_two_points (x x' : M.F) : convex_hull_like_set {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [op_zero_right]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, smul_dist_add, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', add_linear_combination]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [add_linear_combination, step_function_submodularity_inequality, step_function_submodularity_inequality, step_function_submodularity_inequality]; push_cast; ring

theorem busemann_zero_of_nonneg_combo {u x x' : M.F} (h : inner_product_form u x = 0) (h' : inner_product_form u x' = 0)
    (h'' : inner_product_form u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : inner_product_form u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ inner_product_form u (c • x ⊞₂ d • x') :=
    (by simp [inner_smul_right_normed_cone_structure, h, h'] : (0 : ℝ) = _).trans_le (additive_pairing u _ _)
  have e := add_linear_combination x x' a b b a
  rw [add_comm b a, ← smul_dist_add] at e
  have up := additive_pairing u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, inner_smul_right_normed_cone_structure] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem busemann_eq_dist_under_isometry {N : finite_strict_complete_distance.{0} K} {d : finite_strict_complete_distance.chain_transfer_class M N} {Ξ : M.F} {h_dense_subspace : N.F}
    (h : finite_strict_complete_distance.asymptotic_cone_structure d Ξ h_dense_subspace) (x y : M.F) : shifted_distance_infimum Ξ x y = dist (d.to_module_map x) (d.to_module_map y) := by
  rw [h.embedding_distance_formula_quotient_embedding_isometry]; rfl

private theorem busemann_le_dist_shifted (Ξ x y : M.F) (t : ℝ≥0) :
    shifted_distance_infimum Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem busemann_as_limit_of_shifted_dist (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (shifted_distance_infimum Ξ x y)) :=
  tendsto_atTop_ciInf (antitone_dist_along_ray_normed_cone_structure Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem busemann_nonneg (Ξ x y : M.F) : 0 ≤ shifted_distance_infimum Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem busemann_le_dist (Ξ x y : M.F) : shifted_distance_infimum Ξ x y ≤ dist x y := by
  simpa [normed_smul_metric_space.zero_smul', normed_smul_metric_space.op_zero_right] using busemann_le_dist_shifted Ξ x y 0

theorem busemann_symm (Ξ x y : M.F) : shifted_distance_infimum Ξ x y = shifted_distance_infimum Ξ y x := by simp only [shifted_distance_infimum, dist_comm]

theorem busemann_triangle_ineq (Ξ x y z : M.F) : shifted_distance_infimum Ξ x z ≤ shifted_distance_infimum Ξ x y + shifted_distance_infimum Ξ y z := by
  obtain ⟨_, _, _, g⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  simpa only [busemann_eq_dist_under_isometry g] using dist_triangle _ _ _

theorem busemann_homogeneous (Ξ x y : M.F) (c : ℝ≥0) : shifted_distance_infimum Ξ (c • x) (c • y) = c * shifted_distance_infimum Ξ x y := by
  obtain ⟨_, d, _, g⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  simp only [busemann_eq_dist_under_isometry g, d.equivariant_map_smul, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]

theorem equal_implies_zero_approximation {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : corner_distance_structure Ξ x y :=
  le_antisymm (by simpa [h] using busemann_le_dist_shifted Ξ x y t) (busemann_nonneg Ξ x y)

theorem corner_distance_structure.pushforward_measure {Ξ x y : M.F} (h : corner_distance_structure Ξ x y) :
    x.pushforward_measure = y.pushforward_measure ∧ norm_from_origin x = norm_from_origin y ∧ inner_product_form Ξ x = inner_product_form Ξ y := by
  obtain ⟨N, d, h_dense_subspace, hg⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  have h_filter_eq : d.to_module_map x = d.to_module_map y := dist_eq_zero.mp ((busemann_eq_dist_under_isometry hg x y).symm.trans h)
  refine ⟨by rw [← d.determinant_preserves_first_component x, ← d.determinant_preserves_first_component y, h_filter_eq],
    by rw [← d.determinant_preserves_norm x, ← d.determinant_preserves_norm y, h_filter_eq], ?_⟩
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure, ← hg.invariant_x x, h_filter_eq, hg.invariant_x y, normed_smul_metric_space.inner_symm_normed_cone_structure]

theorem busemann_parallel_zero_iff_eq {x y : M.F} : corner_distance_structure 0 x y ↔ x = y := by
  simp only [corner_distance_structure, shifted_distance_infimum, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right, ciInf_const, dist_eq_zero]

section weight_function_bounds

variable {Ξ h_dense_subspace : M.F} (h_stabilizer_36 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace)

include h_stabilizer_36

theorem busemann_eq_dist_on_ray {y y' : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) (hy' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y') :
    shifted_distance_infimum Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, to_onnf_abbrev⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  exact (busemann_eq_dist_under_isometry to_onnf_abbrev y y').trans (isometry_preserves_dist_and_inner h_stabilizer_36 to_onnf_abbrev hy hy').1

theorem busemann_inequality_on_ray {x y u : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) (hu : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace u) :
    inner_product_form x u ≤ inner_product_form y u + shifted_distance_infimum Ξ x y * norm_from_origin u := by
  obtain ⟨N, d, V, to_onnf_abbrev⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  have h := inner_lipschitz_in_second_arg (d.to_module_map u) (d.to_module_map x) (d.to_module_map y)
  rw [inner_symm_normed_cone_structure (d.to_module_map u), inner_symm_normed_cone_structure (d.to_module_map u), d.determinant_preserves_norm, ← busemann_eq_dist_under_isometry to_onnf_abbrev,
    (isometry_preserves_dist_and_inner h_stabilizer_36 to_onnf_abbrev hy hu).2] at h
  nlinarith [d.determinant_increases_distance x u]

theorem busemann_parallel_dist_comparison {x x' y y' : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y) (hy' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y')
    (h : corner_distance_structure Ξ x y) (h' : corner_distance_structure Ξ x' y') :
    inner_product_form x x' ≤ inner_product_form y y' ∧ (inner_product_form y y' ≤ inner_product_form x x' → corner_distance_structure Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, to_onnf_abbrev⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  have ex := dist_eq_zero.1 ((busemann_eq_dist_under_isometry to_onnf_abbrev x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((busemann_eq_dist_under_isometry to_onnf_abbrev x' y').symm.trans h')
  have hk := (isometry_preserves_dist_and_inner h_stabilizer_36 to_onnf_abbrev hy hy').2
  have hp : inner_product_form x x' ≤ inner_product_form y y' := by simpa [ex, ex', hk] using d.determinant_increases_distance x x'
  refine ⟨hp, fun independent_on_Z => (busemann_eq_dist_under_isometry to_onnf_abbrev _ _).trans ?_⟩
  rw [d.equivariant_map_additive (by rw [ex, ex', hk]; exact le_antisymm independent_on_Z hp), d.equivariant_map_additive hk, ex, ex', dist_self]

theorem busemann_pythagorean_ineq {x y : ℕ → M.F} (hy : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace (y i))
    (h : ∀ i, corner_distance_structure Ξ (x i) (y i)) (N : ℕ) :
    norm_from_origin (stab_preserved_under x N) ^ 2 + shifted_distance_infimum Ξ (stab_preserved_under x N) (stab_preserved_under y N) ^ 2 ≤ norm_from_origin (stab_preserved_under y N) ^ 2 := by
  obtain ⟨N', d, V', to_onnf_abbrev⟩ := finite_strict_complete_distance.approximation_embedding_existence M Ξ
  have e i : d.to_module_map (x i) = d.to_module_map (y i) := dist_eq_zero.1 ((busemann_eq_dist_under_isometry to_onnf_abbrev _ _).symm.trans (h i))
  have hm : d.to_module_map (stab_preserved_under y N) = stab_preserved_under (fun i => d.to_module_map (y i)) N :=
    isometry_commutes_with_partial_sum h_stabilizer_36.halfspace_nonempty
      (fun u hu u' hu' => (busemann_eq_dist_under_isometry to_onnf_abbrev u u').symm.trans (busemann_eq_dist_on_ray h_stabilizer_36 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := weighted_barycenter_optimality (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.to_module_map (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.to_module_map (stab_preserved_under x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.to_module_map (stab_preserved_under x N)) (d.to_module_map (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (stab_preserved_under x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← busemann_eq_dist_under_isometry to_onnf_abbrev]
    exact pow_le_pow_left₀ (busemann_nonneg _ _ _) (busemann_le_dist _ _ _) 2
  have sum_x_coords := (weighted_average_properties x N).2.1
  have cross_term_matrix := (weighted_average_properties (fun i => d.to_module_map (y i)) N).2.1
  simp only [← e, d.determinant_preserves_norm] at cross_term_matrix
  simp only [e] at cross_term_matrix
  rw [← stab_preserved_under, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, cross_term_matrix, ← hm,
    ← busemann_eq_dist_under_isometry to_onnf_abbrev, d.determinant_preserves_norm] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end weight_function_bounds

theorem relation_preserved_under_shift_probabilistic_independence_bounds {Ξ V V₁ V₂ x x' : M.F} (h : corner_distance_structure Ξ x x') (o₁ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V₁)
    (o₂ : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V V₂) (k₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V₁ x) (k₁' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V₁ Ξ) (k₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V₂ x')
    (k₂' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V V₂ Ξ) : corner_distance_structure (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair V W → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V W z → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz h_stabilizer_36 t => by
    rw [smul_dist_add]
    exact ((o.smul t).indep_add_assoc (o.mirror_smul_pair hz t) (o.mirror_smul_pair (o.mirror_smul_x h_stabilizer_36 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : shifted_distance_infimum Ξ x x' = 0)) (busemann_nonneg _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using op_lipschitz (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem invariant_under_b_change {a b b' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (x i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b' (x i))
    (hy : ∀ k, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (y k) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    finite_strict_complete_distance.is_pow_of_succ (M := M) ((⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    finite_strict_complete_distance.is_pow_of_succ (M := M) ((⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  adjoin_derivation_lift.invariant_under_b_change h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end entropy_decomposition_determinant.probabilistic_independence_bounds
