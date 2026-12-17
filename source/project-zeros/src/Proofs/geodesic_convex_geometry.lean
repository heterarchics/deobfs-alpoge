module

public import Proofs.convex_geometry_busemann
public import Proofs.segment_distance_geometry

@[expose] public section

open Filter Topology Set
namespace entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

private theorem complement_of_unit_interval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem geodesic_witness_exists (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : between_geodesic_inequality x y t (convex_comb_preserved x y t) :=
  fun z => convex_combination_distance_bound_convex_geometry_busemann_2 x y z ht

theorem half_in_unit_interval_geodesic_square_embedding : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem geodesic_distance_property (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (convex_comb_preserved x y t) = t * dist x y := (geodesic_witness_exists x y ht).left ht

theorem geodesic_dist_to_endpoint (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (convex_comb_preserved x y t) y = (1 - t) * dist x y := (geodesic_witness_exists x y ht).right ht

theorem geodesic_dist_between_params_geodesic_segment_properties_3 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (convex_comb_preserved x y s) (convex_comb_preserved x y t) = |s - t| * dist x y :=
  (geodesic_witness_exists x y hs).dist_low_eq_up (geodesic_witness_exists x y ht) hs ht

theorem geodesic_uniqueness {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = convex_comb_preserved x y t := by
  have h := convex_combination_distance_bound_convex_geometry_busemann_2 x y p ht
  rw [dist_comm p x] at h
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := convex_comb_preserved x y t)])

theorem geodesic_at_zero_is_x (x y : X) : convex_comb_preserved x y 0 = x :=
  (geodesic_uniqueness ⟨le_rfl, zero_le_one⟩ (by simp) (by simp)).symm

theorem geodesic_symmetry_geodesic_segment_properties_3 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : convex_comb_preserved x y t = convex_comb_preserved y x (1 - t) :=
  geodesic_uniqueness (complement_of_unit_interval ht)
    (le_of_eq (by rw [dist_comm y, geodesic_dist_to_endpoint x y ht, dist_comm y x]))
    (le_of_eq (by rw [dist_comm _ x, geodesic_distance_property x y ht, sub_sub_cancel, dist_comm y x]))

theorem midpoint_comm_x (x y : X) : mid x y = mid y x := by
  show convex_comb_preserved x y (1 / 2) = convex_comb_preserved y x (1 / 2)
  rw [geodesic_symmetry_geodesic_segment_properties_3 x y half_in_unit_interval_geodesic_square_embedding]; norm_num

theorem midpoint_distance_upper_bound_convex_geometry_busemann (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (convex_combination_distance_bound_convex_geometry_busemann_2 x y z half_in_unit_interval_geodesic_square_embedding).trans_eq (by ring)

theorem weighted_sum_in {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩

theorem geodesic_of_geodesics_geodesic_segment_properties_3 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : convex_comb_preserved (convex_comb_preserved x y r) (convex_comb_preserved x y s) t = convex_comb_preserved x y ((1 - t) * r + t * s) := by
  have h1 := convex_combination_distance_bound_convex_geometry_busemann_2 (convex_comb_preserved x y r) (convex_comb_preserved x y s) x ht
  have h2 := convex_combination_distance_bound_convex_geometry_busemann_2 (convex_comb_preserved x y r) (convex_comb_preserved x y s) y ht
  simp only [geodesic_dist_between_params_geodesic_segment_properties_3 x y hr hs, mul_pow, sq_abs, geodesic_distance_property x y hr,
    geodesic_distance_property x y hs, dist_comm y, geodesic_dist_to_endpoint x y hr, geodesic_dist_to_endpoint x y hs] at h1 h2
  have hu := weighted_sum_in hr hs ht
  refine geodesic_uniqueness hu (by nlinarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))]) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (dist_nonneg (x := x) (y := y))]

theorem geodesic_commutes_with_lipschitz_isometry {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (convex_comb_preserved x y t) = convex_comb_preserved (f x) (f y) t :=
  geodesic_uniqueness ht ((hf.dist_le_mul _ _).trans (by simp [geodesic_distance_property x y ht, h]))
    ((hf.dist_le_mul _ _).trans (by simp [geodesic_dist_to_endpoint x y ht, h]))

theorem geodesic_lipschitz_in_second_arg_geodesic_segment_properties_3 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (convex_comb_preserved x y t) (convex_comb_preserved x y' t) ≤ t * dist y y' := by
  have h1 := convex_combination_distance_bound_convex_geometry_busemann_2 x y (convex_comb_preserved x y' t) ht
  have h2 := convex_combination_distance_bound_convex_geometry_busemann_2 x y' y ht
  rw [dist_comm (convex_comb_preserved x y' t) x, geodesic_distance_property x y' ht, dist_comm (convex_comb_preserved x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (dist_nonneg (x := y) (y := y')),
    dist_nonneg (x := convex_comb_preserved x y' t) (y := convex_comb_preserved x y t)]

theorem geodesic_convexity_inequality_convex_geometry_busemann_2 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (convex_comb_preserved x y t) (convex_comb_preserved x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := geodesic_lipschitz_in_second_arg_geodesic_segment_properties_3 y' x x' (complement_of_unit_interval ht)
  rw [← geodesic_symmetry_geodesic_segment_properties_3 x y' ht, ← geodesic_symmetry_geodesic_segment_properties_3 x' y' ht] at h
  linarith [dist_triangle (convex_comb_preserved x y t) (convex_comb_preserved x y' t) (convex_comb_preserved x' y' t), geodesic_lipschitz_in_second_arg_geodesic_segment_properties_3 x y y' ht]

theorem geodesic_continuous_in_all_args {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => convex_comb_preserved (x i) (y i) (t i)) l (𝓝 (convex_comb_preserved a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (g := fun i => dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (convex_comb_preserved (x i) (y i) (t i)) (convex_comb_preserved a b (t i)) (convex_comb_preserved a b τ), (h i).1,
      (h i).2, geodesic_convexity_inequality_convex_geometry_busemann_2 (x i) (y i) a b (h i), geodesic_dist_between_params_geodesic_segment_properties_3 a b (h i) hτ,
      dist_nonneg (x := x i) (y := a), dist_nonneg (x := y i) (y := b)]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem geodesic_quadratic_inequality (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have hm1 := convex_combination_distance_bound_convex_geometry_busemann_2 x' y x ht
  have exponential_inverse_for_level_two := convex_combination_distance_bound_convex_geometry_busemann_2 x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at exponential_inverse_for_level_two
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (convex_comb_preserved x' y t)) 2
  have height_of_finite_family_nonneg : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq height_of_finite_family_nonneg, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left exponential_inverse_for_level_two ht.1,
    sq_nonneg ((1 - t) * dist x (convex_comb_preserved x' y t) - t * dist y' (convex_comb_preserved x' y t))]

theorem convexity_four_point_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := geodesic_quadratic_inequality a b d c half_in_unit_interval_geodesic_square_embedding
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem product_upper_set (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := geodesic_quadratic_inequality x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

end entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
