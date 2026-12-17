module

public import Proofs.normed_cone_structure_2
public import Proofs.convex_geometry_midpoint_bounds
import Proofs.weighted_barycenter_norm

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
theorem dist_smul_nnreal (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  normed_smul_metric_space.dist_smul_eq_mul_dist_v2 a x y
@[simp] theorem zero_smul_eq_zero_normed_cone_structure_3 (x : X) : (0 : ℝ≥0) • x = 0 := normed_smul_metric_space.zero_smul' x
@[simp] theorem smul_zero_eq_zero_normed_cone_structure_3 (a : ℝ≥0) : a • (0 : X) = 0 := inner_product_identities.smul_zero_eq_zero_normed_cone_structure_3 a
theorem norm_nonneg_normed_cone_structure_3 (x : X) : 0 ≤ p_adic_norm_formula x := inner_product_identities.norm_nonneg_normed_cone_structure_3 x
@[simp] theorem norm_zero_normed_cone_structure_3 : p_adic_norm_formula (0 : X) = 0 := inner_product_identities.norm_zero_normed_cone_structure_3
theorem norm_eq_zero_iff_normed_cone_structure {x : X} : p_adic_norm_formula x = 0 ↔ x = 0 := dist_eq_zero
theorem norm_smul_nnreal (a : ℝ≥0) (x : X) : p_adic_norm_formula (a • x) = a * p_adic_norm_formula x := inner_product_identities.norm_smul_nnreal a x
theorem hermitian_trace_form_symmetric (x y : X) : fin_sum_inclusion x y = fin_sum_inclusion y x := inner_product_identities.hermitian_trace_form_symmetric x y
theorem norm_sq_eq_sq_norm (x : X) : fin_sum_inclusion x x = p_adic_norm_formula x ^ 2 := inner_product_identities.norm_sq_eq_sq_norm x
@[simp] theorem inner_zero_right_normed_cone_structure_3 (x : X) : fin_sum_inclusion x 0 = 0 := inner_product_identities.inner_zero_right_normed_cone_structure_3 x
@[simp] theorem zero_cone_shift_subtraction_properties (x : X) : fin_sum_inclusion 0 x = 0 := inner_product_identities.zero_cone_shift_subtraction_properties x
theorem dist_sq_expansion_normed_cone_structure (x y : X) : dist x y ^ 2 = p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 - 2 * fin_sum_inclusion x y :=
  inner_product_identities.dist_sq_expansion_normed_cone_structure x y
theorem inner_le_norm_mul_norm_normed_cone_structure_3 (x y : X) : |fin_sum_inclusion x y| ≤ p_adic_norm_formula x * p_adic_norm_formula y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold fin_sum_inclusion p_adic_norm_formula
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem continuous_inner_product_identities_2 : Continuous fun p : X × X => fin_sum_inclusion p.1 p.2 := by
  unfold fin_sum_inclusion p_adic_norm_formula
  fun_prop
theorem smul_continuous_nnreal_normed_cone_structure : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := inner_product_identities.smul_continuous_nnreal_normed_cone_structure
theorem inner_isometry_preserved {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : fin_sum_inclusion (f x) (f y) = fin_sum_inclusion x y := by
  unfold fin_sum_inclusion p_adic_norm_formula
  rw [← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq]
end Metric
theorem bracket_group_invariant (a b : ℝ≥0) (x y : X) : fin_sum_inclusion (a • x) (b • y) = a * b * fin_sum_inclusion x y :=
  inner_product_identities.bracket_group_invariant a b x y
theorem additive_pairing (z x y : X) : fin_sum_inclusion z x + fin_sum_inclusion z y ≤ fin_sum_inclusion z (x ⊞₂ y) := inner_product_identities.additive_pairing z x y
theorem norm_sq_expansion (x y : X) : p_adic_norm_formula (x ⊞₂ y) ^ 2 = p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2 + 2 * fin_sum_inclusion x y :=
  inner_product_identities.norm_sq_expansion x y
theorem shift_preserves_distance_orthogonal_shift_algebra (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' :=
  inner_product_identities.shift_preserves_distance_orthogonal_shift_algebra x y x' y'
theorem dist_op_right (x y : X) : dist x (x ⊞₂ y) = p_adic_norm_formula y := inner_product_identities.dist_op_right x y
theorem inner_mixed_difference_bound (x x' y y' : X) : fin_sum_inclusion x y - fin_sum_inclusion x' y - fin_sum_inclusion x y' + fin_sum_inclusion x' y' ≤ dist x x' * dist y y' :=
  inner_product_identities.inner_mixed_difference_bound x x' y y'
theorem convex_hull_like_set.shift_associativity {K : Set X} (h : convex_hull_like_set K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := inner_product_identities.midpoint_assoc h hx hy hz
theorem op_commutativity (x y : X) : x ⊞₂ y = y ⊞₂ x := inner_product_identities.op_commutativity x y
@[simp] theorem op_zero_right (x : X) : x ⊞₂ 0 = x := inner_product_identities.op_zero_right x
@[simp] theorem midpoint_zero_left (x : X) : 0 ⊞₂ x = x := by rw [op_commutativity, op_zero_right]
theorem box_equivariant (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := inner_product_identities.box_equivariant a x y
theorem op_smul_add (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x :=
  inner_product_identities.op_smul_add a b x
theorem geodesic_smul_comm (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • katet_metric_space.to_transfer_data x y t = katet_metric_space.to_transfer_data (a • x) (a • y) t := inner_product_identities.geodesic_smul_comm a x y ht
theorem geodesic_eq_op (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    katet_metric_space.to_transfer_data x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := inner_product_identities.geodesic_eq_op x y ht
theorem midpoint_eq_half_midpoint_sum (x y : X) : katet_metric_space.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  show _ = (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • _)
  norm_num [smul_smul]
theorem inner_lipschitz_in_second_arg (x y y' : X) : fin_sum_inclusion x y - fin_sum_inclusion x y' ≤ p_adic_norm_formula x * dist y y' := by
  simpa [p_adic_norm_formula] using inner_mixed_difference_bound x 0 y y'
theorem cross_inner_product_approx (x y y' : X) : |fin_sum_inclusion x y - fin_sum_inclusion x y'| ≤ p_adic_norm_formula x * dist y y' :=
  abs_sub_le_iff.mpr ⟨inner_lipschitz_in_second_arg x y y', dist_comm y y' ▸ inner_lipschitz_in_second_arg x y' y⟩
theorem inner_smul_left_nnreal (a : ℝ≥0) (x y : X) : fin_sum_inclusion (a • x) y = a * fin_sum_inclusion x y :=
  inner_product_identities.inner_smul_left_nnreal a x y
theorem inner_smul_right_normed_cone_structure (a : ℝ≥0) (x y : X) : fin_sum_inclusion x (a • y) = a * fin_sum_inclusion x y :=
  inner_product_identities.inner_smul_right_normed_cone_structure a x y
theorem bregman_is_convex_function (z : X) : katet_metric_space.midpoint_convex_function (fin_sum_inclusion z) := inner_product_identities.bregman_is_convex_function z
theorem op_continuous : Continuous fun p : X × X => p.1 ⊞₂ p.2 := inner_product_identities.op_continuous
theorem op_characterization {w x y : X} (h : p_adic_norm_formula w ≤ p_adic_norm_formula (x ⊞₂ y)) (h' : p_adic_norm_formula (x ⊞₂ y) ^ 2 ≤ fin_sum_inclusion w x + fin_sum_inclusion w y) :
    w = x ⊞₂ y := inner_product_identities.op_characterization h h'

theorem isometry_preserves_midpoint_sum {Y : Type*} [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y x
  have hy := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y y
  have hp := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann (f x) (f y) (f (katet_metric_space.mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (katet_metric_space.mid x y) x) 2
  have choice_q_H_pi_bound := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (katet_metric_space.mid x y) y) 2
  simp [h, dist_comm (katet_metric_space.mid x y), dist_comm y x] at l1 choice_q_H_pi_bound hx hy hp
  have hm : f (katet_metric_space.mid x y) = katet_metric_space.mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem convex_cone_closed_under_midpoint_sum {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : katet_metric_space.convex_set K := fun x hx y hy t ht => by
  rw [geodesic_eq_op x y ht]
  exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem convex_cone_closed_under_midpoint_sum_mem {K : Set X} (h : katet_metric_space.convex_set K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K :=
  hs 2 _ (h x hx y hy _ inner_product_identities.rational_lattice_point_mem_iff_integer)
theorem proj_norm_and_minimizer {K : Set X} (h : katet_metric_space.closed_convex_nonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    fin_sum_inclusion z (katet_metric_space.proj K z) = p_adic_norm_formula (katet_metric_space.proj K z) ^ 2 ∧
      ∀ u ∈ K, fin_sum_inclusion z u ≤ fin_sum_inclusion (katet_metric_space.proj K z) u :=
  inner_product_identities.proj_norm_and_minimizer h hs z
theorem weighted_barycenter_properties [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * fin_sum_inclusion (x i) u ≤ fin_sum_inclusion (katet_metric_space.choice_function_from_family s w x) u) ∧
      ∑ i ∈ s, w i * fin_sum_inclusion (x i) (katet_metric_space.choice_function_from_family s w x) = p_adic_norm_formula (katet_metric_space.choice_function_from_family s w x) ^ 2 :=
  inner_product_identities.weighted_barycenter_properties s w x h0 h1
theorem avg_eq_smul_midpoint (x : ℕ → X) (n : ℕ) :
    katet_metric_space.iterative_convex_combination x n = ((n : ℝ≥0) + 1)⁻¹ • average_in_convex_set x (n + 1) :=
  inner_product_identities.avg_eq_smul_midpoint x n
theorem sum_dist_le_dist_midpoint (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, fin_sum_inclusion z (x i) ≤ fin_sum_inclusion z (average_in_convex_set x n) :=
  inner_product_identities.sum_dist_le_dist_midpoint z x n
theorem antitone_dist_along_ray_normed_cone_structure (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  inner_product_identities.antitone_dist_along_ray_normed_cone_structure V x y
theorem norm_one_scalar_multiple (x : X) : katet_metric_space.lipschitz_path (fun t : ℝ≥0 => t • x) (p_adic_norm_formula x) := fun s t =>
  (normed_smul_metric_space.dist_smul_eq s t x).trans (mul_comm _ _)
theorem norm_smul_eq_inner (x n : X) : katet_metric_space.eval_right_branch (fun t : ℝ≥0 => t • x) n = fin_sum_inclusion x n :=
  inner_product_identities.norm_smul_eq_inner x n
end normed_smul_metric_space

end entropy_decomposition_determinant
