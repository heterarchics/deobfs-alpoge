module

public import Proofs.convex_geometry_busemann
public import Proofs.segment_distance_properties

@[expose] public section

open Filter Topology Set
namespace entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem geodesic_point_in_space (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : between_geodesic_inequality x y t (is_isometric_embedding_convex_comb x y t) := fun z => convex_combination_distance_bound_convex_geometry_busemann_2 x y z ht

theorem half_in_unit_interval_inner_product_identities_3 : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem geodesic_dist_from_start (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (is_isometric_embedding_convex_comb x y t) = t * dist x y :=
  (geodesic_point_in_space x y ht).left ht

theorem geodesic_dist_to_end (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (is_isometric_embedding_convex_comb x y t) y = (1 - t) * dist x y :=
  (geodesic_point_in_space x y ht).right ht

theorem geodesic_dist_between_params_geodesic_segment_properties_2 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (is_isometric_embedding_convex_comb x y s) (is_isometric_embedding_convex_comb x y t) = |s - t| * dist x y := (geodesic_point_in_space x y hs).lift_dist_eq_dist (geodesic_point_in_space x y ht) hs ht

theorem geodesic_uniqueness {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = is_isometric_embedding_convex_comb x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := convex_combination_distance_bound_convex_geometry_busemann_2 x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem geodesic_at_zero_is_start (x y : X) : is_isometric_embedding_convex_comb x y 0 = x := (geodesic_uniqueness (by simp) (by simp) (by simp)).symm

theorem geodesic_symmetry_geodesic_segment_properties_2 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : is_isometric_embedding_convex_comb x y t = is_isometric_embedding_convex_comb y x (1 - t) := by
  refine geodesic_uniqueness ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, geodesic_dist_to_end x y ht, dist_comm]
  · rw [dist_comm, geodesic_dist_from_start x y ht, dist_comm, sub_sub_cancel]

theorem midpoint_symmetric_convex_geometry_busemann (x y : X) : mid x y = mid y x := by
  rw [mid, geodesic_symmetry_geodesic_segment_properties_2 x y half_in_unit_interval_inner_product_identities_3, mid]
  norm_num

theorem midpoint_distance_inequality_convex_geometry_busemann (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from convex_combination_distance_bound_convex_geometry_busemann_2 x y z half_in_unit_interval_inner_product_identities_3]

theorem convex_combination_in_unit_interval {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem geodesic_of_geodesics_geodesic_segment_properties_2 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : is_isometric_embedding_convex_comb (is_isometric_embedding_convex_comb x y r) (is_isometric_embedding_convex_comb x y s) t = is_isometric_embedding_convex_comb x y ((1 - t) * r + t * s) := by
  have hu := convex_combination_in_unit_interval hr hs ht
  refine (geodesic_uniqueness ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [geodesic_dist_between_params_geodesic_segment_properties_2 x y hr hu, geodesic_dist_between_params_geodesic_segment_properties_2 x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [geodesic_dist_between_params_geodesic_segment_properties_2 x y hu hs, geodesic_dist_between_params_geodesic_segment_properties_2 x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem isometry_preserves_geodesics {Y : Type*} [MetricSpace Y] [katet_metric_space Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (is_isometric_embedding_convex_comb x y t) = is_isometric_embedding_convex_comb (f x) (f y) t := by
  refine geodesic_uniqueness ht ?_ ?_
  · simpa [h, geodesic_dist_from_start x y ht] using hf.dist_le_mul x (is_isometric_embedding_convex_comb x y t)
  · simpa [h, geodesic_dist_to_end x y ht] using hf.dist_le_mul (is_isometric_embedding_convex_comb x y t) y

theorem geodesic_lipschitz_in_second_arg_geodesic_segment_properties_2 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (is_isometric_embedding_convex_comb x y t) (is_isometric_embedding_convex_comb x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := convex_combination_distance_bound_convex_geometry_busemann_2 x y' (is_isometric_embedding_convex_comb x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (convex_combination_distance_bound_convex_geometry_busemann_2 x y y' ht) ht.1
  rw [dist_comm _ x, geodesic_dist_from_start x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem geodesic_convexity_inequality_convex_geometry_busemann_2 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (is_isometric_embedding_convex_comb x y t) (is_isometric_embedding_convex_comb x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := geodesic_lipschitz_in_second_arg_geodesic_segment_properties_2 x y y' ht
  have h₂ := geodesic_lipschitz_in_second_arg_geodesic_segment_properties_2 y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← geodesic_symmetry_geodesic_segment_properties_2 x y' ht, ← geodesic_symmetry_geodesic_segment_properties_2 x' y' ht] at h₂
  linarith [dist_triangle (is_isometric_embedding_convex_comb x y t) (is_isometric_embedding_convex_comb x y' t) (is_isometric_embedding_convex_comb x' y' t)]

theorem geodesic_tendsto {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => is_isometric_embedding_convex_comb (x i) (y i) (t i)) l (𝓝 (is_isometric_embedding_convex_comb a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← geodesic_dist_between_params_geodesic_segment_properties_2 a b (h i) hτ]
  linarith [geodesic_convexity_inequality_convex_geometry_busemann_2 (x i) (y i) a b (h i), dist_triangle (is_isometric_embedding_convex_comb (x i) (y i) (t i)) (is_isometric_embedding_convex_comb a b (t i)) (is_isometric_embedding_convex_comb a b τ)]

theorem convexity_quadrilateral_inequality (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (convex_combination_distance_bound_convex_geometry_busemann_2 x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (convex_combination_distance_bound_convex_geometry_busemann_2 x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (is_isometric_embedding_convex_comb x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (is_isometric_embedding_convex_comb x' y t) - t * dist y' (is_isometric_embedding_convex_comb x' y t))]

theorem geodesic_four_point_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := convexity_quadrilateral_inequality a b d c half_in_unit_interval_inner_product_identities_3
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem product_upper_set (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := convexity_quadrilateral_inequality x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
