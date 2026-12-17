module

public import Proofs.inner_product_identities

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
open katet_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem half_in_unit_interval_geodesic_square_embedding : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

private lemma boxplus_two_decomposition (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • convex_comb_preserved x y (1 / 2) := rfl

theorem op_commutativity (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (midpoint_comm_x x y)

theorem additive_pairing (z x y : X) : inner_product_form z x + inner_product_form z y ≤ inner_product_form z (x ⊞₂ y) := by
  have := bregman_is_convex_function z x y (1 / 2) half_in_unit_interval_geodesic_square_embedding
  rw [boxplus_two_decomposition, inner_smul_right_normed_cone_structure]; push_cast; linarith

theorem norm_sq_expansion (x y : X) : norm_from_origin (x ⊞₂ y) ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 + 2 * inner_product_form x y := by
  rw [boxplus_two_decomposition, norm_smul_nnreal, mul_pow, norm_geodesic_sq_expansion x y half_in_unit_interval_geodesic_square_embedding]; push_cast; ring

theorem op_lipschitz (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := geodesic_convexity_inequality_convex_geometry_busemann_2 x y x' y' half_in_unit_interval_geodesic_square_embedding
  rw [boxplus_two_decomposition, boxplus_two_decomposition, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]; push_cast; linarith

theorem inner_op_left (x y : X) : inner_product_form x (x ⊞₂ y) = norm_from_origin x ^ 2 + inner_product_form x y := by
  have e := dist_sq_expansion_normed_cone_structure x (convex_comb_preserved x y (1 / 2))
  rw [geodesic_distance_property x y half_in_unit_interval_geodesic_square_embedding] at e
  rw [boxplus_two_decomposition, inner_smul_right_normed_cone_structure]; push_cast
  linarith [norm_geodesic_sq_expansion x y half_in_unit_interval_geodesic_square_embedding, dist_sq_expansion_normed_cone_structure x y]

theorem dist_op_right (x y : X) : dist x (x ⊞₂ y) = norm_from_origin y := by
  have e := dist_sq_expansion_normed_cone_structure x (x ⊞₂ y)
  rw [norm_sq_expansion, inner_op_left] at e
  exact (sq_eq_sq₀ dist_nonneg (norm_nonneg_normed_cone_structure_3 y)).1 (by linarith)

theorem inner_mixed_difference_bound (x x' y y' : X) :
    inner_product_form x y - inner_product_form x' y - inner_product_form x y' + inner_product_form x' y' ≤ dist x x' * dist y y' := by
  linarith [katet_metric_space.product_upper_set x x' y y', dist_sq_expansion_normed_cone_structure x y, dist_sq_expansion_normed_cone_structure x' y, dist_sq_expansion_normed_cone_structure x y',
    dist_sq_expansion_normed_cone_structure x' y']

theorem op_continuous : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [op_lipschitz p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem op_characterization_sq {w x y : X} (h : norm_from_origin w ^ 2 ≤ norm_from_origin (x ⊞₂ y) ^ 2)
    (h' : norm_from_origin (x ⊞₂ y) ^ 2 ≤ inner_product_form w x + inner_product_form w y) :
    w = x ⊞₂ y :=
  eq_of_norm_sum_le_inner (by linarith [additive_pairing w x y])

theorem op_characterization {w x y : X} (h : norm_from_origin w ≤ norm_from_origin (x ⊞₂ y))
    (h' : norm_from_origin (x ⊞₂ y) ^ 2 ≤ inner_product_form w x + inner_product_form w y) : w = x ⊞₂ y :=
  op_characterization_sq (pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 w) h 2) h'

theorem smul_dist_add (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [boxplus_two_decomposition, boxplus_two_decomposition, ← inner_product_identities.geodesic_smul_comm a x y half_in_unit_interval_geodesic_square_embedding, smul_smul, smul_smul, mul_comm]

theorem op_smul_add (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := geodesic_same_point_inner_product_identities_3_3 x (a := a) (b := b) (c := (a + b) / 2) half_in_unit_interval_geodesic_square_embedding (by push_cast; ring)
  rw [boxplus_two_decomposition, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem op_zero_right (x : X) : x ⊞₂ 0 = x := by
  have := op_smul_add (1 : ℝ≥0) 0 x
  rwa [one_smul, normed_smul_metric_space.zero_smul', add_zero, one_smul] at this

theorem geodesic_eq_op (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    convex_comb_preserved x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := additive_pairing x (a • x) (b • y)
  have hy := additive_pairing y (a • x) (b • y)
  have hp := norm_sq_expansion (a • x) (b • y)
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, ha, hb] at hx
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm, inner_symm_normed_cone_structure y x, ha, hb] at hy
  rw [norm_smul_nnreal, norm_smul_nnreal, smul_invariant_dist, ha, hb] at hp
  apply eq_of_norm_sum_le_inner
  rw [norm_geodesic_sq_expansion x y ht, hp, inner_symm_normed_cone_structure (convex_comb_preserved x y t)]
  have hg := bregman_is_convex_function (a • x ⊞₂ b • y) x y t ht
  rw [inner_symm_normed_cone_structure _ x, inner_symm_normed_cone_structure _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem inner_op_smul (V x : X) (s : ℝ≥0) : inner_product_form V (x ⊞₂ s • V) = inner_product_form V x + s * norm_from_origin V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [normed_smul_metric_space.zero_smul', op_zero_right]
  have h := inner_op_left (s • V) x
  rw [op_commutativity (s • V) x, inner_smul_left_nnreal, inner_smul_left_nnreal, norm_smul_nnreal] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem op_smul_same_add (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := additive_pairing x (x ⊞₂ s • V) (r • V)
  rw [inner_op_left, inner_symm_normed_cone_structure x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply op_characterization_sq <;>
    simp only [norm_sq_expansion, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure _ V, inner_op_smul] at h ⊢ <;>
    push_cast <;> linarith

theorem antitone_dist_along_ray_normed_cone_structure (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← op_smul_same_add, ← op_smul_same_add]
  simpa using op_lipschitz (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem sum_dist_le_dist_midpoint (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, inner_product_form z (x i) ≤ inner_product_form z (average_in_convex_set x n) := by
  induction n with
  | zero => simp [normed_smul_metric_space.average_in_convex_set, inner_zero_right_normed_cone_structure_3]
  | succ n ih =>
    rw [Finset.sum_range_succ, normed_smul_metric_space.average_in_convex_set]
    linarith [additive_pairing z (average_in_convex_set x n) (x n)]

theorem avg_eq_smul_midpoint (x : ℕ → X) (n : ℕ) :
    iterative_convex_combination x n = ((n : ℝ≥0) + 1)⁻¹ • average_in_convex_set x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [op_commutativity, op_zero_right]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [katet_metric_space.iterative_convex_combination, ih, geodesic_eq_op _ _ hτ, smul_smul, e1, e2, ← smul_dist_add]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem midpoint_assoc (h : convex_hull_like_set K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, inner_product_form c (x ⊞₂ y ⊞₂ z) = inner_product_form c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [norm_sq_eq_sq_norm] at h1
  rw [norm_sq_eq_sq_norm, inner_symm_normed_cone_structure] at h2
  exact eq_of_norm_sum_le_inner (by linarith)

end Flat

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
