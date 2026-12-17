module

public import Proofs.normed_cone_structure_2
public import Proofs.geodesic_convexity_inequality

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
open katet_metric_space

section Metric
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem smul_zero_eq_zero_normed_cone_structure_3 (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa [normed_smul_metric_space.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem norm_nonneg_normed_cone_structure_3 (x : X) : 0 ≤ norm_from_origin x := dist_nonneg

theorem norm_zero_normed_cone_structure_3 : norm_from_origin (0 : X) = 0 := dist_self _

theorem norm_smul_nnreal (a : ℝ≥0) (x : X) : norm_from_origin (a • x) = a * norm_from_origin x := by
  simpa only [normed_smul_metric_space.norm_from_origin, entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.smul_zero_eq_zero_normed_cone_structure_3] using normed_smul_metric_space.dist_smul_eq_mul_dist_v2 a x (0 : X)

theorem inner_symm_normed_cone_structure (x y : X) : inner_product_form x y = inner_product_form y x := by
  simp [normed_smul_metric_space.inner_product_form, dist_comm, add_comm]

theorem norm_sq_eq_sq_norm (x : X) : inner_product_form x x = norm_from_origin x ^ 2 := by
  simp [normed_smul_metric_space.inner_product_form]

theorem inner_zero_right_normed_cone_structure_3 (x : X) : inner_product_form x 0 = 0 := by
  simp [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.norm_from_origin]

theorem zero_cone_shift_subtraction_properties (x : X) : inner_product_form 0 x = 0 := by
  rw [inner_symm_normed_cone_structure, inner_zero_right_normed_cone_structure_3]

theorem dist_sq_expansion_normed_cone_structure (x y : X) : dist x y ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 - 2 * inner_product_form x y := by
  unfold normed_smul_metric_space.inner_product_form
  ring

theorem eq_of_norm_sum_le_inner {x y : X} (h : norm_from_origin x ^ 2 + norm_from_origin y ^ 2 ≤ 2 * inner_product_form x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_sq_expansion_normed_cone_structure x y, dist_nonneg (x := x) (y := y)])

theorem smul_continuous_nnreal_normed_cone_structure : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, normed_smul_metric_space.dist_smul_eq])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem inner_smul_smul_nnreal_inner_product_identities_3 (a : ℝ≥0) (x y : X) : inner_product_form (a • x) (a • y) = a ^ 2 * inner_product_form x y := by
  unfold normed_smul_metric_space.inner_product_form
  rw [norm_smul_nnreal, norm_smul_nnreal, normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem geodesic_smul_comm (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • convex_comb_preserved x y t = convex_comb_preserved (a • x) (a • y) t := by
  apply geodesic_uniqueness ht <;>
    simp [normed_smul_metric_space.dist_smul_eq_mul_dist_v2, geodesic_distance_property x y ht, geodesic_dist_to_endpoint x y ht, mul_left_comm]

theorem geodesic_same_point_inner_product_identities_3_3 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    convex_comb_preserved (a • x) (b • x) t = c • x := by
  symm
  apply geodesic_uniqueness ht <;> rw [normed_smul_metric_space.dist_smul_eq, normed_smul_metric_space.dist_smul_eq, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem geodesic_from_zero (x : X) {t : ℝ≥0} (ht : t ≤ 1) : convex_comb_preserved 0 x t = t • x := by
  simpa [normed_smul_metric_space.zero_smul'] using
    geodesic_same_point_inner_product_identities_3_3 x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem inner_smul_left_le_inner_product_identities_3_3 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * inner_product_form x y ≤ inner_product_form (a • x) y := by
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [geodesic_from_zero x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at derivation_valuation_transfer_from_hypotheses
  rw [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.inner_product_form, norm_smul_nnreal]
  unfold normed_smul_metric_space.norm_from_origin
  nlinarith

theorem inner_smul_left_eq_le_one {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : inner_product_form (a • x) y = a * inner_product_form x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [normed_smul_metric_space.zero_smul', zero_cone_shift_subtraction_properties]
  have h := inner_smul_left_le_inner_product_identities_3_3 ha y (a • x)
  rw [inner_smul_smul_nnreal_inner_product_identities_3, inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [inner_smul_left_le_inner_product_identities_3_3 ha x y]

theorem inner_smul_left_nnreal (a : ℝ≥0) (x y : X) : inner_product_form (a • x) y = a * inner_product_form x y := by
  rcases le_total a 1 with h | h
  · exact inner_smul_left_eq_le_one h x y
  have e := inner_smul_left_eq_le_one (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem inner_smul_right_normed_cone_structure (a : ℝ≥0) (x y : X) : inner_product_form x (a • y) = a * inner_product_form x y := by
  rw [inner_symm_normed_cone_structure, inner_smul_left_nnreal, inner_symm_normed_cone_structure]

theorem smul_invariant_dist (a b : ℝ≥0) (x y : X) : inner_product_form (a • x) (b • y) = a * b * inner_product_form x y := by
  rw [inner_smul_left_nnreal, inner_smul_right_normed_cone_structure, mul_assoc]

theorem le_of_mul_le_all {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem bregman_is_convex_function (z : X) : midpoint_convex_function (inner_product_form z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * inner_product_form z x + t * inner_product_form z y - inner_product_form z (convex_comb_preserved x y t)) ≤
      ((1 - t) * norm_from_origin x ^ 2 + t * norm_from_origin y ^ 2 - t * (1 - t) * dist x y ^ 2
        - norm_from_origin (convex_comb_preserved x y t) ^ 2) / 2 := fun T => by
    have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 x y (T • z) ht
    simp only [dist_sq_expansion_normed_cone_structure (T • z), inner_smul_left_nnreal] at derivation_valuation_transfer_from_hypotheses
    linarith
  linarith [le_of_mul_le_all key]

theorem norm_geodesic_sq_expansion (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    norm_from_origin (convex_comb_preserved x y t) ^ 2 =
      (1 - t) ^ 2 * norm_from_origin x ^ 2 + t ^ 2 * norm_from_origin y ^ 2 + 2 * t * (1 - t) * inner_product_form x y := by
  have bound_monotone_exponent := convex_combination_distance_bound_convex_geometry_busemann_2 x y (0 : X) ht
  simp only [dist_comm (0 : X), ← normed_smul_metric_space.norm_from_origin.eq_1, dist_sq_expansion_normed_cone_structure x y] at bound_monotone_exponent
  have hp := bregman_is_convex_function (convex_comb_preserved x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (bregman_is_convex_function x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (bregman_is_convex_function y x y t ht) ht.1
  rw [norm_sq_eq_sq_norm] at hp hx hy
  rw [inner_symm_normed_cone_structure y x] at hy
  rw [inner_symm_normed_cone_structure (convex_comb_preserved x y t) x, inner_symm_normed_cone_structure (convex_comb_preserved x y t) y] at hp
  apply le_antisymm <;> nlinarith

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
