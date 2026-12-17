module

public import Proofs.geodesic_convexity_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.integral_data

private theorem sum_sq_bound_implies_coordinate_bound {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512) (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem scaled_product_bound_geodesic_convexity_bounds {u r δ : ℝ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  have h1 : |r * (u - 16)| ≤ δ := by
    rw [abs_mul, abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hu
  rw [abs_le] at h1 hr' ⊢
  constructor <;> linarith [h1.1, h1.2, hr'.1, hr'.2]

private theorem quadratic_form_bound_geodesic_convexity_bounds_2 {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l) (hα : 8 - 2 * δ ≤ α)
    (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  have h1 : (8 - 3 * δ) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) hl 2
  have h2 : (8 - 2 * δ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) hα 2
  have h3 : X * α ≤ 40 * δ := by nlinarith [sq_nonneg δ]
  refine le_of_mul_le_mul_right (a := α) (h3.trans ?_) (by linarith)
  nlinarith

theorem euclidean_dist_le_l1 (x y x' y' : ℝ) : dist (!₂[x, y] : euclidean_plane) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  linarith

private theorem polar_point_near_target {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (h_last_bound : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) : dist (l • !₂[Real.cos θ, Real.sin θ] : euclidean_plane) !₂[0, 8] ≤ 17 * δ := by
  have hs := (Real.sin_pos_of_mem_Ioo hθ).le
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    have hc := abs_nonneg (Real.cos θ)
    refine (one_le_sq_iff₀ (add_nonneg hc hs)).1 ?_
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.cos θ), mul_nonneg hc hs]
  have h2 := mul_le_mul_of_nonneg_left h1 h_last_bound.le
  have h3 := mul_le_mul_of_nonneg_left (Real.sin_le_one θ) h_last_bound.le
  have h4 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_mul, abs_of_pos h_last_bound] at hX
    rw [abs_le] at hl ⊢
    constructor <;> linarith [hl.1, hl.2]
  rw [show (l • !₂[Real.cos θ, Real.sin θ] : euclidean_plane) = !₂[l * Real.cos θ, l * Real.sin θ] by
    ext i; fin_cases i <;> simp]
  refine (euclidean_dist_le_l1 ..).trans ?_
  rw [sub_zero]
  linarith

variable {P : Type} (G : convex_space P)

private theorem convex_combination_distance_bound_geodesic_convexity_bounds {a b q : P} {r δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.is_isometric_embedding_convex_comb a b r) ≤ 8 + 2 * δ := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have h := G.count_ones hr' (G.d_convex_comb a b r hr').1 (G.d_convex_comb a b r hr').2 q
  rw [G.d_symm _ q, G.d_symm a q, G.d_symm b q] at h
  have h1 := mul_le_mul hα hβ (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left ha (sub_pos.2 hr.2).le
  have h3 := mul_le_mul_of_nonneg_left hb hr.1.le
  exact le_of_abs_le (abs_le_of_sq_le_sq (by nlinarith) (by linarith))

theorem existence_of_approximate_configuration (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.is_isometric_embedding_convex_comb a b r) ∧
      HasDerivAt (fun s => G.d q (G.is_isometric_embedding_convex_comb a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.is_isometric_embedding_convex_comb a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → euclidean_plane) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → euclidean_plane) i) ≤ 17 * δ := by
  have vec_dot_prop := G.product_upper_set a q b q'
  rw [G.d_symm a q, G.d_symm b q'] at vec_dot_prop
  obtain ⟨hu, boolean_component_weight⟩ := sum_sq_bound_implies_coordinate_bound hδ.le (by linarith) hs
  have hab : 0 < G.d a b := by linarith [(abs_le.1 hu).1]
  obtain ⟨r, hr, hd⟩ := G.geodesic_distance_differentiable_germ_geodesic_isometry_2 a b q (r₀ := 1 / 2) (r₁ := 1 / 2 + δ / 16) (by norm_num)
    (by linarith) (by linarith)
  have h_r_in_interval : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα := scaled_product_bound_geodesic_convexity_bounds hu h_r_in_interval (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hβ := scaled_product_bound_geodesic_convexity_bounds (r := 1 - r) hu ⟨by linarith [h_r_in_interval.2], by linarith [h_r_in_interval.1]⟩
    (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hα' : 8 - 2 * δ ≤ r * G.d a b := by linarith [(abs_le.1 hα).1]
  have hβ' : 8 - 2 * δ ≤ (1 - r) * G.d a b := by linarith [(abs_le.1 hβ).1]
  have bound_monotone_exponent := convex_combination_distance_bound_geodesic_convexity_bounds G hδ.le hδ1 h_r_in_interval ha hb hα' hβ'
  have h_upper_bound_7 := convex_combination_distance_bound_geodesic_convexity_bounds G hδ.le hδ1 h_r_in_interval ha' hb' hα' hβ'
  have distance_triangle_ineq := G.d_triangle_ineq q (G.is_isometric_embedding_convex_comb a b r) q'
  rw [G.d_symm (G.is_isometric_embedding_convex_comb a b r) q'] at distance_triangle_ineq
  have ideal_restriction_norm_bound : 8 - 3 * δ ≤ G.d q (G.is_isometric_embedding_convex_comb a b r) := by linarith [(abs_le.1 boolean_component_weight).1]
  have h_last_bound : 0 < G.d q (G.is_isometric_embedding_convex_comb a b r) := by linarith
  obtain ⟨k, hk⟩ := slope_preserved_under_ring_map G hab hd
  obtain ⟨h1, h2⟩ := geodesic_derivative_inequality G a b q h_r_in_interval hk
  have hX : |G.d q (G.is_isometric_embedding_convex_comb a b r) * k| ≤ 7 * δ :=
    abs_le.2 ⟨neg_le.1 (quadratic_form_bound_geodesic_convexity_bounds_2 hδ.le hδ1 ideal_restriction_norm_bound hβ' (by linarith)), quadratic_form_bound_geodesic_convexity_bounds_2 hδ.le hδ1 ideal_restriction_norm_bound hα' (by linarith)⟩
  have from_membership : |k| < 1 := by
    rw [abs_mul, abs_of_pos h_last_bound] at hX
    exact lt_of_mul_lt_mul_left (by linarith) h_last_bound.le
  obtain ⟨θ, hθ, rfl⟩ := polar_decomposition_of_continuous_linear_map from_membership
  refine ⟨r, h_r_in_interval, θ, hθ, hab, h_last_bound, hk, fun i => ?_⟩
  fin_cases i
  · refine (euclidean_dist_le_l1 ..).trans ?_
    rw [sub_zero, abs_zero, ← abs_neg, show -(-(r * G.d a b) - -8) = r * G.d a b - 8 by ring]
    linarith
  · refine (euclidean_dist_le_l1 ..).trans ?_
    rw [sub_zero, abs_zero]
    linarith
  · exact polar_point_near_target hθ h_last_bound (abs_le.2 ⟨by linarith, by linarith⟩) hX

theorem convex_combination_lipschitz_geodesic_convexity_bounds_2 {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (l_ne_one : ∑ i, l i = 1) {A B : ι → euclidean_plane}
    {η : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) : dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le ..).trans ?_
  calc ∑ i, dist (l i • A i) (l i • B i) ≤ ∑ i, l i * η := sum_le_sum fun i _ => by
        rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
        exact mul_le_mul_of_nonneg_left (h i) (hl i)
    _ = η := by rw [← sum_mul, l_ne_one, one_mul]

theorem convexity_inequality {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (l_ne_one : ∑ i, l i = 1) {A B : ι → euclidean_plane}
    {η R : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have key : ∀ i, x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2 ≤ 4 * R * η := fun i => by
    have h1 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
    have h2 := convex_combination_lipschitz_geodesic_convexity_bounds_2 hl l_ne_one h
    rw [dist_comm] at h2
    have h3 := pow_le_pow_left₀ (hx0 i) (hx i) 2
    have h4 : dist (∑ j, l j • B j) (B i) - dist (∑ j, l j • A j) (A i) ≤ 2 * η := by linarith [h i]
    have h5 := mul_le_mul_of_nonneg_left h4 (dist_nonneg (x := ∑ j, l j • B j) (y := B i))
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right (hR i) (dist_nonneg.trans (h i))
    nlinarith [sq_nonneg (dist (∑ j, l j • B j) (B i) - dist (∑ j, l j • A j) (A i))]
  calc _ ≤ ∑ i, l i * (4 * R * η) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hl i)
    _ = _ := by rw [← sum_mul, l_ne_one, one_mul]

theorem unit_ball_convex_decomposition (p : euclidean_plane) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → euclidean_plane) j = p + !₂[0, 3] := by
  have h0 := abs_le.1 ((PiLp.norm_apply_le p 0).trans hp)
  have h1 := abs_le.1 ((PiLp.norm_apply_le p 1).trans hp)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · simp [Fin.sum_univ_three]; ring
  · ext i
    fin_cases i
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]

end entropy_decomposition_determinant.integral_data
