module

public import Proofs.inner_product_identities

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
open katet_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem half_in_unit_interval_inner_product_identities_3 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

theorem add2_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, midpoint_symmetric_convex_geometry_busemann]

theorem inner_add_le_right (z x y : X) : inner_product_form z x + inner_product_form z y ≤ inner_product_form z (x ⊞₂ y) := by
  have h := bregman_is_convex_function z x y _ half_in_unit_interval_inner_product_identities_3
  rw [box, bregman_smul_right, mid, NNReal.coe_ofNat]
  linarith

theorem norm_add_sq_x (x y : X) : norm_from_origin (x ⊞₂ y) ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 + 2 * inner_product_form x y := by
  rw [box, norm_smul_normed_cone_structure, mul_pow, mid, norm_squared_geodesic_midpoint x y half_in_unit_interval_inner_product_identities_3, NNReal.coe_ofNat]; ring

theorem shift_isometry (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have h := geodesic_convexity_inequality_convex_geometry_busemann_2 x y x' y' half_in_unit_interval_inner_product_identities_3
  rw [box, box, ultrametric_quotient_smul_dist, mid, mid, NNReal.coe_ofNat]
  linarith

theorem inner_infop_first_arg (x y : X) : inner_product_form x (x ⊞₂ y) = norm_from_origin x ^ 2 + inner_product_form x y := by
  have h := dist_sq_formula_geodesic_square_embedding x (is_isometric_embedding_convex_comb x y (1 / 2))
  rw [geodesic_dist_from_start x y half_in_unit_interval_inner_product_identities_3, mul_pow, dist_sq_formula_geodesic_square_embedding x y, norm_squared_geodesic_midpoint x y half_in_unit_interval_inner_product_identities_3] at h
  rw [box, bregman_smul_right, mid, NNReal.coe_ofNat]
  linarith

theorem dist_self_add_eq_norm (x y : X) : dist x (x ⊞₂ y) = norm_from_origin y := by
  rw [← pow_left_inj₀ dist_nonneg (norm_nonneg_normed_cone_structure_2 y) two_ne_zero, dist_sq_formula_geodesic_square_embedding, inner_infop_first_arg, norm_add_sq_x]; ring

theorem inner_sub_sub_le_dist_mul (x x' y y' : X) : inner_product_form x y - inner_product_form x' y - inner_product_form x y' + inner_product_form x' y' ≤ dist x x' * dist y y' := by
  have h := product_upper_set x x' y y'
  simp only [dist_sq_formula_geodesic_square_embedding] at h
  linarith

theorem infop_continuous : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => (shift_isometry _ _ _ _).trans ?_).continuous
  have h₁ : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  have h₂ : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  rw [NNReal.coe_ofNat]
  linarith

theorem midpoint_eq_of_diam_bound {w x y : X} (h : norm_from_origin w ≤ norm_from_origin (x ⊞₂ y)) (h' : norm_from_origin (x ⊞₂ y) ^ 2 ≤ inner_product_form w x + inner_product_form w y) : w = x ⊞₂ y := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 w) h 2
  have h₂ := inner_add_le_right w x y
  exact norm_eq_of_inequality (by linarith)

theorem eq_infop_of_norm_sq_and_inner {w x y : X} (h : norm_from_origin w ^ 2 ≤ norm_from_origin (x ⊞₂ y) ^ 2) (h' : norm_from_origin (x ⊞₂ y) ^ 2 ≤ inner_product_form w x + inner_product_form w y) :
    w = x ⊞₂ y := midpoint_eq_of_diam_bound (le_of_sq_le_sq h (norm_nonneg_normed_cone_structure_2 _)) h'

theorem smul_sup_x (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [box, box, mid, mid, ← geodesic_smul_compat a x y half_in_unit_interval_inner_product_identities_3, ← mul_smul, ← mul_smul, mul_comm]

theorem midpoint_smul_add (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  rw [box, mid, geodesic_same_point_inner_product_identities_3_2 x (c := (a + b) / 2) half_in_unit_interval_inner_product_identities_3 (by push_cast; ring), ← mul_smul,
    mul_div_cancel₀ _ two_ne_zero]

theorem infop_zero_right (x : X) : x ⊞₂ 0 = x := by
  simpa only [one_smul, zero_smul', add_zero] using midpoint_smul_add 1 0 x

theorem convex_combo_eq_nnnreal_smul (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    is_isometric_embedding_convex_comb x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have h₁ : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have h₂ : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hn : norm_from_origin ((1 - t).toNNReal • x ⊞₂ t.toNNReal • y) ^ 2 =
      (1 - t) ^ 2 * norm_from_origin x ^ 2 + t ^ 2 * norm_from_origin y ^ 2 + 2 * t * (1 - t) * inner_product_form x y := by
    rw [norm_add_sq_x, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, smul_distance_invariant, h₁, h₂]; ring
  refine eq_infop_of_norm_sq_and_inner (by rw [hn, norm_squared_geodesic_midpoint x y ht]) ?_
  have hx := mul_le_mul_of_nonneg_left (bregman_is_convex_function x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (bregman_is_convex_function y x y t ht) ht.1
  rw [inner_self_eq_norm_sq_normed_cone_structure_2] at hx hy
  rw [dist_symm_normed_cone_structure y x] at hy
  rw [hn, bregman_smul_right, bregman_smul_right, h₁, h₂, dist_symm_normed_cone_structure (is_isometric_embedding_convex_comb x y t) x, dist_symm_normed_cone_structure (is_isometric_embedding_convex_comb x y t) y]
  linarith

theorem norm_add_smul_identity (V x : X) (s : ℝ≥0) : inner_product_form V (x ⊞₂ s • V) = inner_product_form V x + s * norm_from_origin V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [zero_smul', infop_zero_right]
  have h := inner_infop_first_arg (s • V) x
  rw [add2_comm, bregman_smul_left, bregman_smul_left, norm_smul_normed_cone_structure] at h
  refine mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs) ?_
  rw [h]; ring

theorem smul_add_collapse (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have hn : norm_from_origin (x ⊞₂ (s + r) • V) ^ 2 = norm_from_origin x ^ 2 + (s + r) ^ 2 * norm_from_origin V ^ 2 + 2 * (s + r) * inner_product_form V x := by
    rw [norm_add_sq_x, norm_smul_normed_cone_structure, bregman_smul_right, dist_symm_normed_cone_structure x, NNReal.coe_add]; ring
  refine eq_infop_of_norm_sq_and_inner (le_of_eq ?_) ?_
  · rw [hn, norm_add_sq_x, norm_add_sq_x, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, bregman_smul_right, bregman_smul_right, dist_symm_normed_cone_structure _ V, dist_symm_normed_cone_structure _ V,
      norm_add_smul_identity]
    ring
  · have hx := inner_add_le_right x (x ⊞₂ s • V) (r • V)
    rw [inner_infop_first_arg, bregman_smul_right, bregman_smul_right, dist_symm_normed_cone_structure x V] at hx
    rw [hn, bregman_smul_right, dist_symm_normed_cone_structure (_ ⊞₂ _) x, dist_symm_normed_cone_structure (_ ⊞₂ _) V, norm_add_smul_identity, norm_add_smul_identity, NNReal.coe_add]
    linarith

theorem dist_translation_antitone (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := fun s t hst => by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  simpa only [smul_add_collapse, dist_self, add_zero] using shift_isometry (x ⊞₂ s • V) (r • V) (y ⊞₂ s • V) (r • V)

theorem norm_partial_sum_le_total (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, inner_product_form z (x i) ≤ inner_product_form z (partial_sum_in_set x n) := by
  induction n with
  | zero => simp [partial_sum_in_set, inner_zero_left_normed_cone_structure_2]
  | succ n ih =>
    rw [Finset.sum_range_succ, partial_sum_in_set]
    exact (add_le_add_left ih _).trans (inner_add_le_right _ _ _)

theorem cvg_seq_eq_scaled_cesaro (x : ℕ → X) (n : ℕ) : iterative_convex_combination x n = ((n : ℝ≥0) + 1)⁻¹ • partial_sum_in_set x (n + 1) := by
  induction n with
  | zero => simp [iterative_convex_combination, partial_sum_in_set, add2_comm (0 : X), infop_zero_right]
  | succ n ih =>
    have hn : (0 : ℝ) < n + 2 := by positivity
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have h₁ : (1 - 1 / (n + 2) : ℝ).toNNReal * ((n : ℝ≥0) + 1)⁻¹ = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 ht.2)]
      push_cast
      field_simp
      ring
    have h₂ : (1 / (n + 2) : ℝ).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ ht.1]
      push_cast
      rw [one_div, add_assoc, one_add_one_eq_two]
    rw [iterative_convex_combination, convex_combo_eq_nnnreal_smul _ _ ht, ih, ← mul_smul, h₁, h₂, ← smul_sup_x, partial_sum_in_set.eq_2 x (n + 1)]

section Flat
variable {K : Set X} {x y z : X}

theorem midpoint_assoc_on_convex_set (h : convex_hull_like_set K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hxy := h.box x hx y hy
  have hn : norm_from_origin (x ⊞₂ y ⊞₂ z) ^ 2 = norm_from_origin (x ⊞₂ (y ⊞₂ z)) ^ 2 := by
    rw [norm_add_sq_x, norm_add_sq_x, norm_add_sq_x, norm_add_sq_x, dist_symm_normed_cone_structure _ z, h.add x hx y hy z hz, h.add y hy z hz x hx,
      dist_symm_normed_cone_structure z x, dist_symm_normed_cone_structure z y]
    ring
  refine eq_infop_of_norm_sq_and_inner hn.le (le_of_eq ?_)
  have hw := h.box _ hxy z hz
  rw [← hn, h.add y hy z hz _ hw, ← add_assoc, ← h.add x hx y hy _ hw, ← h.add _ hxy z hz _ hw, inner_self_eq_norm_sq_normed_cone_structure_2]

end Flat

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
