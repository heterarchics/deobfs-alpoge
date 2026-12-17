module

public import Proofs.geodesic_convexity_bounds_2

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.integral_data

private theorem sum_sq_bound_implies_near_16 {u v δ : ℝ} (hδ : 0 ≤ δ) (hq : u ^ 2 + v ^ 2 ≤ 512)
    (hs : 32 - δ ^ 2 / 32 ≤ u + v) :
    |u - 16| ≤ δ ∧ |v - 16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v - 16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u - 16)]) hδ⟩

private theorem scaled_near_16_bound {u r δ : ℝ} (hu : |u - 16| ≤ δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hr' : |r - 1 / 2| ≤ δ / 16) :
    |r * u - 8| ≤ 2 * δ := by
  obtain ⟨hu0, hu1⟩ := abs_le.1 hu
  obtain ⟨hr0, hr1⟩ := abs_le.1 hr'
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hr.1.le (sub_nonneg.2 hu1),
    mul_nonneg hr.1.le (by linarith : 0 ≤ u - 16 + δ),
    mul_nonneg (sub_nonneg.2 hr.2.le) (by linarith : (0 : ℝ) ≤ δ)]

private theorem quadratic_form_bound_geodesic_convexity_bounds_3 {l α X δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hl : 8 - 3 * δ ≤ l)
    (hα : 8 - 2 * δ ≤ α) (h : l ^ 2 + α ^ 2 + 2 * X * α ≤ 128) : X ≤ 7 * δ := by
  by_contra! hX
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (by linarith : 0 ≤ l + (8 - 3 * δ)),
    mul_nonneg (sub_nonneg.2 hα) (by linarith : 0 ≤ α + (8 - 2 * δ)),
    mul_lt_mul_of_pos_right hX (by linarith : 0 < α),
    mul_le_mul_of_nonneg_left hα (by linarith : 0 ≤ 7 * δ),
    mul_nonneg hδ (by linarith : 0 ≤ 16 - 8 * δ)]

theorem dist_le_l1_norm (x y x' y' : ℝ) : dist (!₂[x, y] : euclidean_plane) !₂[x', y'] ≤ |x - x'| + |y - y'| := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]
  nlinarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y')), sq_abs (x - x'),
    sq_abs (y - y')]

private theorem polar_point_near_0_8 {l θ δ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (h_last_bound_3 : 0 < l) (hl : |l - 8| ≤ 3 * δ)
    (hX : |l * Real.cos θ| ≤ 7 * δ) :
    dist (l • !₂[Real.cos θ, Real.sin θ] : euclidean_plane) !₂[0, 8] ≤ 17 * δ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1 : 1 ≤ |Real.cos θ| + Real.sin θ := by
    nlinarith [sq_abs (Real.cos θ), Real.sin_sq_add_cos_sq θ,
      mul_nonneg (abs_nonneg (Real.cos θ)) (sub_nonneg.2 (Real.abs_cos_le_one θ)),
      mul_nonneg hs.le (sub_nonneg.2 (Real.sin_le_one θ))]
  rw [abs_mul, abs_of_pos h_last_bound_3] at hX
  obtain ⟨l_ne_one, linear_le_tower⟩ := abs_le.1 hl
  have e : (l • !₂[Real.cos θ, Real.sin θ] : euclidean_plane) = !₂[l * Real.cos θ, l * Real.sin θ] := by
    ext i; fin_cases i <;> simp
  have h2 : |l * Real.sin θ - 8| ≤ 10 * δ := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 h_last_bound_3.le,
      mul_le_mul_of_nonneg_left (Real.sin_le_one θ) h_last_bound_3.le,
      mul_nonneg h_last_bound_3.le (abs_nonneg (Real.cos θ))]
  rw [e]
  refine (dist_le_l1_norm _ _ _ _).trans ?_
  rw [sub_zero, abs_mul, abs_of_pos h_last_bound_3]
  linarith

variable {P : Type} (G : convex_space P)

private theorem convex_combination_dist_bound_geodesic_convexity_bounds {a b q : P} {r δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ha : G.d q a ^ 2 ≤ 128) (hb : G.d q b ^ 2 ≤ 128) (hα : 8 - 2 * δ ≤ r * G.d a b)
    (hβ : 8 - 2 * δ ≤ (1 - r) * G.d a b) : G.d q (G.convex_comb_preserved a b r) ≤ 8 + 2 * δ := by
  have hs := G.d_convex_comb a b r ⟨hr.1.le, hr.2.le⟩
  have hc := G.count_ones ⟨hr.1.le, hr.2.le⟩ hs.1 hs.2 q
  rw [G.distance_symmetric_cone_color_count (G.convex_comb_preserved a b r) q, G.distance_symmetric_cone_color_count a q, G.distance_symmetric_cone_color_count b q] at hc
  have hm := mul_le_mul hα hβ (by linarith) (by linarith : 0 ≤ r * G.d a b)
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hr.2.le),
    mul_le_mul_of_nonneg_left hb hr.1.le,
    mul_self_lt_mul_self (by linarith) h, sq_nonneg δ]

theorem existence_approximate_configuration (a b q q' : P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (ha : G.d q a ^ 2 ≤ 128)
    (hb : G.d q b ^ 2 ≤ 128) (ha' : G.d q' a ^ 2 ≤ 128) (hb' : G.d q' b ^ 2 ≤ 128)
    (hs : 32 - δ ^ 2 / 32 ≤ G.d a b + G.d q q') :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.convex_comb_preserved a b r) ∧
      HasDerivAt (fun s => G.d q (G.convex_comb_preserved a b s)) (-Real.cos θ * G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r * G.d a b), 0], !₂[(1 - r) * G.d a b, 0],
        G.d q (G.convex_comb_preserved a b r) • !₂[Real.cos θ, Real.sin θ]] : Fin 3 → euclidean_plane) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → euclidean_plane) i) ≤ 17 * δ := by
  have hq := G.product_upper_set a q b q'
  rw [G.distance_symmetric_cone_color_count a q, G.distance_symmetric_cone_color_count b q'] at hq
  obtain ⟨hu, boolean_component_weight⟩ := sum_sq_bound_implies_near_16 hδ.le (by linarith) hs
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hv1, global_presentation_existence_conjecture_trivial⟩ := abs_le.1 boolean_component_weight
  have hab : 0 < G.d a b := by linarith
  obtain ⟨r, ⟨hr1, norm_inv_two_real_le_one⟩, hd⟩ := G.geodesic_distance_differentiable_germ_geodesic_isometry_3 a b q (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by linarith : (1 : ℝ) / 2 < 1 / 2 + δ / 16) (by linarith)
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ := mean_value_theorem_interval G hab hd
  obtain ⟨h1, h_coeff_eq_5⟩ := abs_le.1 (scaled_near_16_bound hu hr (abs_le.2 ⟨by linarith, by linarith⟩))
  have hr' : 1 - r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨h2, h2'⟩ := abs_le.1 (scaled_near_16_bound hu hr' (abs_le.2 ⟨by linarith, by linarith⟩))
  have e1 := convex_combination_dist_bound_geodesic_convexity_bounds G hδ.le hδ1 hr ha hb (by linarith) (by linarith)
  have e2 := convex_combination_dist_bound_geodesic_convexity_bounds G hδ.le hδ1 hr ha' hb' (by linarith) (by linarith)
  have eval_rename_sum_inr_eq_aeval_map := G.distance_triangle_inequality_entropy_valuation_growth q (G.convex_comb_preserved a b r) q'
  rw [G.distance_symmetric_cone_color_count (G.convex_comb_preserved a b r) q'] at eval_rename_sum_inr_eq_aeval_map
  have hl : |G.d q (G.convex_comb_preserved a b r) - 8| ≤ 3 * δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hc := geodesic_distance_derivative_inequalities G a b q hr hk
  have x1 := quadratic_form_bound_geodesic_convexity_bounds_3 hδ.le hδ1 (by linarith) (by linarith) (hc.1.trans ha)
  have c0_prime_bound := quadratic_form_bound_geodesic_convexity_bounds_3 (l := G.d q (G.convex_comb_preserved a b r)) (α := (1 - r) * G.d a b)
    (X := -(G.d q (G.convex_comb_preserved a b r) * k)) hδ.le hδ1 (by linarith) (by linarith) (by nlinarith [hc.2])
  have hD : 0 < G.d q (G.convex_comb_preserved a b r) := by linarith
  have from_membership : |k| < 1 := by
    rw [abs_lt]; constructor <;> by_contra! h
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
    · linarith [mul_le_mul_of_nonneg_left h hD.le]
  obtain ⟨θ, hθ, rfl⟩ := continuous_linear_map_polar_form from_membership
  refine ⟨r, hr, θ, hθ, hab, hD, hk, ?_⟩
  intro i; fin_cases i
  iterate 2
    refine (dist_le_l1_norm _ _ _ _).trans ?_
    rw [sub_self, abs_zero, add_zero, abs_le]; constructor <;> linarith
  exact polar_point_near_0_8 hθ hD hl (abs_le.2 ⟨by linarith, by linarith⟩)

theorem convex_combination_lipschitz_geodesic_convexity_bounds_3 {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (l_ne_one : ∑ i, l i = 1)
    {A B : ι → euclidean_plane} {η : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) :
    dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le_of_le univ (d := fun i => l i * η) fun i _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, l_ne_one, one_mul])
  rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
  exact mul_le_mul_of_nonneg_left (h i) (hl i)

theorem approximation_H0_inequality {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i) (l_ne_one : ∑ i, l i = 1)
    {A B : ι → euclidean_plane} {η R : ℝ} (h : ∀ i, dist (A i) (B i) ≤ η) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR : ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i * (x i ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) ≤ 4 * R * η := by
  have hc := convex_combination_lipschitz_geodesic_convexity_bounds_3 hl l_ne_one h
  rw [dist_comm] at hc
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hl i)).trans_eq
    (by rw [← Finset.sum_mul, l_ne_one, one_mul])
  have h4 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
  have hy := @dist_nonneg _ _ (∑ j, l j • A j) (A i)
  generalize dist (∑ j, l j • A j) (A i) = y at h4 hy ⊢
  have := hx i; have := hR i; have := hx0 i; have := h i; have hη := dist_nonneg.trans (h i)
  rcases le_total y (x i) with h' | h'
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * η - (x i - y)) (by linarith : 0 ≤ x i + y),
      mul_nonneg hη (by linarith : 0 ≤ 2 * R - x i - y)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h') (by linarith : 0 ≤ y + x i),
      mul_nonneg (by linarith : 0 ≤ R) hη]

theorem unit_ball_convex_cover (p : euclidean_plane) (hp : ‖p‖ ≤ 1) : ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → euclidean_plane) j = p + !₂[0, 3] := by
  have hc : ∀ i, |p i| ≤ 1 := fun i =>
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le p i).trans hp)
  obtain ⟨h0, k_nonneg⟩ := abs_le.1 (hc 0)
  obtain ⟨h1, h_coeff_eq_5⟩ := abs_le.1 (hc 1)
  refine ⟨![(5 - p 1 - p 0) / 16, (5 - p 1 + p 0) / 16, (p 1 + 3) / 8], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · ext i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

end entropy_decomposition_determinant.integral_data
