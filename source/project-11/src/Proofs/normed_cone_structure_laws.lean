module

public import Proofs.normed_cone_structure
public import Proofs.convex_projection_bounds
import Proofs.projection_distance_identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace normed_smul_metric_space
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]
section Metric
omit [katet_metric_space X]
theorem dist_smul_eq_smul_dist_normed_cone_structure (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := ultrametric_quotient_smul_dist a x y
@[simp] theorem zero_smul_eq_zero_normed_cone_structure_2 (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
@[simp] theorem norm_smul_zero (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul_eq_zero_normed_cone_structure_2 (0 : X), ← mul_smul, mul_zero]
theorem norm_nonneg_normed_cone_structure_2 (x : X) : 0 ≤ norm_from_origin x := dist_nonneg
@[simp] theorem norm_zero_normed_cone_structure_2 : norm_from_origin (0 : X) = 0 := dist_self _
theorem norm_eq_zero_iff_normed_cone_structure {x : X} : norm_from_origin x = 0 ↔ x = 0 := dist_eq_zero
theorem norm_smul_normed_cone_structure (a : ℝ≥0) (x : X) : norm_from_origin (a • x) = a * norm_from_origin x := by
  rw [norm_from_origin, norm_from_origin, ← dist_smul_eq_smul_dist_normed_cone_structure, norm_smul_zero]
theorem dist_symm_normed_cone_structure (x y : X) : inner_product_form x y = inner_product_form y x := by rw [inner_product_form, inner_product_form, dist_comm, add_comm]
theorem inner_self_eq_norm_sq_normed_cone_structure_2 (x : X) : inner_product_form x x = norm_from_origin x ^ 2 := by simp [inner_product_form]
@[simp] theorem inner_zero_left_normed_cone_structure_2 (x : X) : inner_product_form x 0 = 0 := by simp [inner_product_form, norm_from_origin]
@[simp] theorem inner_zero_right_normed_cone_structure_2 (x : X) : inner_product_form 0 x = 0 := by rw [dist_symm_normed_cone_structure, inner_zero_left_normed_cone_structure_2]
theorem dist_sq_formula_geodesic_square_embedding (x y : X) : dist x y ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 - 2 * inner_product_form x y := by rw [inner_product_form]; ring
theorem inner_le_norm_mul_norm_normed_cone_structure_2 (x y : X) : |inner_product_form x y| ≤ norm_from_origin x * norm_from_origin y := by
  have h₁ : dist x y ≤ norm_from_origin x + norm_from_origin y := dist_triangle_right x y 0
  have h₂ : |norm_from_origin x - norm_from_origin y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), norm_nonneg_normed_cone_structure_2 x, norm_nonneg_normed_cone_structure_2 y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (norm_from_origin x - norm_from_origin y)]) h₂
  rw [sq_abs] at h₄
  rw [inner_product_form, abs_le]
  constructor <;> nlinarith
theorem inner_continuous_normed_cone_structure_2 : Continuous fun p : X × X => inner_product_form p.1 p.2 := by unfold inner_product_form norm_from_origin; fun_prop
theorem continuous_nnreal_smul : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := inner_product_identities.continuous_nnreal_smul
theorem inner_preserved_by_isometry_normed_cone_structure {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    inner_product_form (f x) (f y) = inner_product_form x y := by simp only [inner_product_form, norm_from_origin, ← h0, hf.dist_eq]
end Metric
theorem smul_distance_invariant (a b : ℝ≥0) (x y : X) : inner_product_form (a • x) (b • y) = a * b * inner_product_form x y := inner_product_identities.smul_distance_invariant a b x y
theorem inner_add_le_right (z x y : X) : inner_product_form z x + inner_product_form z y ≤ inner_product_form z (x ⊞₂ y) := inner_product_identities.inner_add_le_right z x y
theorem norm_add_sq_x (x y : X) : norm_from_origin (x ⊞₂ y) ^ 2 = norm_from_origin x ^ 2 + norm_from_origin y ^ 2 + 2 * inner_product_form x y := inner_product_identities.norm_add_sq_x x y
theorem shift_isometry (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := inner_product_identities.shift_isometry x y x' y'
theorem dist_self_add_eq_norm (x y : X) : dist x (x ⊞₂ y) = norm_from_origin y := inner_product_identities.dist_self_add_eq_norm x y
theorem inner_sub_sub_le_dist_mul (x x' y y' : X) : inner_product_form x y - inner_product_form x' y - inner_product_form x y' + inner_product_form x' y' ≤ dist x x' * dist y y' := inner_product_identities.inner_sub_sub_le_dist_mul x x' y y'
theorem convex_hull_like_set.shift_assoc {K : Set X} (h : convex_hull_like_set K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := inner_product_identities.midpoint_assoc_on_convex_set h hx hy hz
theorem add2_comm (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, katet_metric_space.midpoint_symmetric_convex_geometry_busemann]
@[simp] theorem infop_zero_right (x : X) : x ⊞₂ 0 = x := inner_product_identities.infop_zero_right x
@[simp] theorem midpoint_zero_left (x : X) : 0 ⊞₂ x = x := by rw [add2_comm, infop_zero_right]
theorem smul_sup_x (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := inner_product_identities.smul_sup_x a x y
theorem midpoint_smul_add (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := inner_product_identities.midpoint_smul_add a b x
theorem geodesic_smul_compat (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • katet_metric_space.is_isometric_embedding_convex_comb x y t = katet_metric_space.is_isometric_embedding_convex_comb (a • x) (a • y) t := inner_product_identities.geodesic_smul_compat a x y ht
theorem convex_combo_eq_nnnreal_smul (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    katet_metric_space.is_isometric_embedding_convex_comb x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := inner_product_identities.convex_combo_eq_nnnreal_smul x y ht
theorem mid_eq_half_smul_midpoint (x y : X) : katet_metric_space.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  rw [box, ← mul_smul]; norm_num
theorem bregman_one_sided_lipschitz (x y y' : X) : inner_product_form x y - inner_product_form x y' ≤ norm_from_origin x * dist y y' := by
  have := inner_sub_sub_le_dist_mul x 0 y y'
  rwa [inner_zero_right_normed_cone_structure_2, inner_zero_right_normed_cone_structure_2, sub_zero, add_zero] at this
theorem bregman_abs_lipschitz (x y y' : X) : |inner_product_form x y - inner_product_form x y'| ≤ norm_from_origin x * dist y y' :=
  abs_sub_le_iff.2 ⟨bregman_one_sided_lipschitz x y y', dist_comm y y' ▸ bregman_one_sided_lipschitz x y' y⟩
theorem bregman_smul_left (a : ℝ≥0) (x y : X) : inner_product_form (a • x) y = a * inner_product_form x y := by
  simpa using smul_distance_invariant a 1 x y
theorem bregman_smul_right (a : ℝ≥0) (x y : X) : inner_product_form x (a • y) = a * inner_product_form x y := by
  simpa using smul_distance_invariant 1 a x y
theorem bregman_is_convex_function (z : X) : katet_metric_space.midpoint_convex_function (inner_product_form z) := inner_product_identities.bregman_is_convex_function z
theorem infop_continuous : Continuous fun p : X × X => p.1 ⊞₂ p.2 := inner_product_identities.infop_continuous
theorem midpoint_eq_of_diam_bound {w x y : X} (h : norm_from_origin w ≤ norm_from_origin (x ⊞₂ y)) (h' : norm_from_origin (x ⊞₂ y) ^ 2 ≤ inner_product_form w x + inner_product_form w y) :
    w = x ⊞₂ y := inner_product_identities.midpoint_eq_of_diam_bound h h'
theorem isometry_preserves_midpoint {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {f : X → Y} (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  rw [box, hs, katet_metric_space.mid, katet_metric_space.isometry_preserves_geodesics hf h (by norm_num)]; rfl
theorem closed_under_smul_and_midpoint_is_convex {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
    katet_metric_space.convex_set K := fun x hx y hy t ht => by
  rw [convex_combo_eq_nnnreal_smul x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem convex_set_closed_under_midop {K : Set X} (h : katet_metric_space.convex_set K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
theorem projection_minimizes_distance_normed_cone_structure {K : Set X} (h : katet_metric_space.closed_convex_nonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    inner_product_form z (katet_metric_space.proj K z) = norm_from_origin (katet_metric_space.proj K z) ^ 2 ∧ ∀ u ∈ K, inner_product_form z u ≤ inner_product_form (katet_metric_space.proj K z) u :=
  inner_product_identities.projection_minimizes_distance_normed_cone_structure h hs z
theorem weighted_average_projection_bound [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * inner_product_form (x i) u ≤ inner_product_form (katet_metric_space.choice_function_from_family s w x) u) ∧
      ∑ i ∈ s, w i * inner_product_form (x i) (katet_metric_space.choice_function_from_family s w x) = norm_from_origin (katet_metric_space.choice_function_from_family s w x) ^ 2 := inner_product_identities.weighted_average_projection_bound s w x h0 h1
theorem cvg_seq_eq_scaled_cesaro (x : ℕ → X) (n : ℕ) : katet_metric_space.iterative_convex_combination x n = ((n : ℝ≥0) + 1)⁻¹ • partial_sum_in_set x (n + 1) :=
  inner_product_identities.cvg_seq_eq_scaled_cesaro x n
theorem norm_partial_sum_le_total (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, inner_product_form z (x i) ≤ inner_product_form z (partial_sum_in_set x n) :=
  inner_product_identities.norm_partial_sum_le_total z x n
theorem dist_translation_antitone (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  inner_product_identities.dist_translation_antitone V x y
theorem ray_param_by_norm (x : X) : katet_metric_space.lipschitz_path (fun t : ℝ≥0 => t • x) (norm_from_origin x) := fun s t => by
  rw [dist_smul_eq, mul_comm]; rfl
theorem seminorm_scalar_mul (x n : X) : katet_metric_space.eval_right_branch (fun t : ℝ≥0 => t • x) n = inner_product_form x n := inner_product_identities.seminorm_scalar_mul x n
end normed_smul_metric_space

end entropy_decomposition_determinant
