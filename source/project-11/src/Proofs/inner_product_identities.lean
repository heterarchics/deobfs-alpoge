module

public import Proofs.normed_cone_structure
public import Proofs.geodesic_convexity

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
open katet_metric_space

section Metric
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem norm_smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem norm_nonneg_normed_cone_structure_2 (x : X) : 0 ≤ norm_from_origin x := dist_nonneg

theorem norm_zero_normed_cone_structure_2 : norm_from_origin (0 : X) = 0 := dist_self _

theorem norm_smul_normed_cone_structure (a : ℝ≥0) (x : X) : norm_from_origin (a • x) = a * norm_from_origin x := by
  rw [norm_from_origin, norm_from_origin, ← ultrametric_quotient_smul_dist, norm_smul_zero]

theorem dist_symm_normed_cone_structure (x y : X) : inner_product_form x y = inner_product_form y x := by rw [inner_product_form, inner_product_form, dist_comm, add_comm]

theorem inner_self_eq_norm_sq_normed_cone_structure_2 (x : X) : inner_product_form x x = norm_from_origin x ^ 2 := by simp [inner_product_form]

theorem inner_zero_left_normed_cone_structure_2 (x : X) : inner_product_form x 0 = 0 := by simp [inner_product_form, norm_from_origin]

theorem inner_zero_right_normed_cone_structure_2 (x : X) : inner_product_form 0 x = 0 := by rw [dist_symm_normed_cone_structure, inner_zero_left_normed_cone_structure_2]

theorem dist_sq_formula_geodesic_square_embedding (x y : X) : dist x y ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 - 2 * inner_product_form x y := by rw [inner_product_form]; ring

theorem norm_eq_of_inequality {x y : X} (h : norm_from_origin x ^ 2 + norm_from_origin y ^ 2 ≤ 2 * inner_product_form x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_sq_formula_geodesic_square_embedding]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_nnreal_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← ultrametric_quotient_smul_dist, ← dist_smul_eq]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem inner_smul_smul_inner_product_identities_3 (a : ℝ≥0) (x y : X) : inner_product_form (a • x) (a • y) = a ^ 2 * inner_product_form x y := by
  rw [inner_product_form, inner_product_form, norm_smul_normed_cone_structure, norm_smul_normed_cone_structure, ultrametric_quotient_smul_dist]; ring

end Metric

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem geodesic_smul_compat (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • is_isometric_embedding_convex_comb x y t = is_isometric_embedding_convex_comb (a • x) (a • y) t := by
  refine geodesic_uniqueness ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [ultrametric_quotient_smul_dist, ultrametric_quotient_smul_dist, geodesic_dist_from_start x y ht]; ring
  · rw [ultrametric_quotient_smul_dist, ultrametric_quotient_smul_dist, geodesic_dist_to_end x y ht]; ring

theorem geodesic_same_point_inner_product_identities_3_2 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    is_isometric_embedding_convex_comb (a • x) (b • x) t = c • x := by
  refine (geodesic_uniqueness ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_smul_eq, dist_smul_eq, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_smul_eq, dist_smul_eq, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem geodesic_zero_left (x : X) {t : ℝ≥0} (ht : t ≤ 1) : is_isometric_embedding_convex_comb 0 x t = t • x := by
  have := geodesic_same_point_inner_product_identities_3_2 x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem inner_smul_left_le_inner_product_identities_3_2 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * inner_product_form x y ≤ inner_product_form (a • x) y := by
  have h := convex_combination_distance_bound_convex_geometry_busemann_2 0 x y (t := a) ⟨a.2, ha⟩
  rw [geodesic_zero_left x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [inner_product_form, inner_product_form, norm_smul_normed_cone_structure]
  simp only [norm_from_origin]
  linarith

theorem inner_smul_left_eq {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : inner_product_form (a • x) y = a * inner_product_form x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', inner_zero_right_normed_cone_structure_2]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (inner_smul_left_le_inner_product_identities_3_2 ha x y)
  have h := inner_smul_left_le_inner_product_identities_3_2 ha y (a • x)
  rw [inner_smul_smul_inner_product_identities_3, dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure y] at h
  linarith

theorem bregman_smul_left (a : ℝ≥0) (x y : X) : inner_product_form (a • x) y = a * inner_product_form x y := by
  rcases le_total a 1 with ha | ha
  · exact inner_smul_left_eq ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := inner_smul_left_eq (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem bregman_smul_right (a : ℝ≥0) (x y : X) : inner_product_form x (a • y) = a * inner_product_form x y := by
  rw [dist_symm_normed_cone_structure, bregman_smul_left, dist_symm_normed_cone_structure]

theorem smul_distance_invariant (a b : ℝ≥0) (x y : X) : inner_product_form (a • x) (b • y) = a * b * inner_product_form x y := by
  rw [bregman_smul_left, bregman_smul_right, mul_assoc]

theorem nonpos_of_n_times_bounded {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem bregman_is_convex_function (z : X) : midpoint_convex_function (inner_product_form z) := fun x y t ht => by
  refine sub_nonpos.1 (nonpos_of_n_times_bounded (C := ((1 - t) * norm_from_origin x ^ 2 + t * norm_from_origin y ^ 2 - t * (1 - t) * dist x y ^ 2
    - norm_from_origin (is_isometric_embedding_convex_comb x y t) ^ 2) / 2) fun T => ?_)
  have h := convex_combination_distance_bound_convex_geometry_busemann_2 x y (T • z) ht
  simp only [dist_sq_formula_geodesic_square_embedding (T • z), bregman_smul_left] at h
  linarith

theorem norm_squared_geodesic_midpoint (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    norm_from_origin (is_isometric_embedding_convex_comb x y t) ^ 2 = (1 - t) ^ 2 * norm_from_origin x ^ 2 + t ^ 2 * norm_from_origin y ^ 2 + 2 * t * (1 - t) * inner_product_form x y := by
  have hxy := dist_sq_formula_geodesic_square_embedding x y
  apply le_antisymm
  · have h := convex_combination_distance_bound_convex_geometry_busemann_2 x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [norm_from_origin] at h ⊢
    linarith
  · have h₁ := bregman_is_convex_function x x y t ht
    have h₂ := dist_sq_formula_geodesic_square_embedding x (is_isometric_embedding_convex_comb x y t)
    rw [geodesic_dist_from_start x y ht, mul_pow, hxy] at h₂
    rw [inner_self_eq_norm_sq_normed_cone_structure_2] at h₁
    linarith

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
