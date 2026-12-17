module

public import Proofs.geodesic_convex_geometry

@[expose] public section

open Filter Topology Set
namespace entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

def stewart_theorem_identity (z x y : X) (t : ℝ) : Prop :=
  dist z (convex_comb_preserved x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem stewart_theorem_identity.symm {z x y : X} {t : ℝ} (h : stewart_theorem_identity z x y t) (ht : t ∈ Icc (0:ℝ) 1) :
    stewart_theorem_identity z y x (1 - t) := by
  unfold stewart_theorem_identity at *
  rw [← geodesic_symmetry_geodesic_segment_properties_3 x y ht, h, dist_comm y x]
  ring

theorem stewart_theorem_identity.monotone_first {z x y : X} {τ t : ℝ} (h : stewart_theorem_identity z x y τ) (h0 : 0 < τ) (hle : τ ≤ t)
    (h1 : t ≤ 1) : stewart_theorem_identity z x y t := by
  have height_of_finite_family_nonneg : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨height_of_finite_family_nonneg.le, h1⟩
  obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u, 0 < u ∧ u ≤ 1 ∧ τ = u * t :=
    ⟨τ / t, div_pos h0 height_of_finite_family_nonneg, (div_le_one height_of_finite_family_nonneg).2 hle, (div_mul_cancel₀ τ height_of_finite_family_nonneg.ne').symm⟩
  have hg : convex_comb_preserved x (convex_comb_preserved x y t) u = convex_comb_preserved x y (u * t) := by
    simpa [geodesic_at_zero_is_x] using geodesic_of_geodesics_geodesic_segment_properties_3 x y (r := 0) ⟨le_rfl, zero_le_one⟩ ht ⟨hu0.le, hu1⟩
  have h2 := convex_combination_distance_bound_convex_geometry_busemann_2 x (convex_comb_preserved x y t) z ⟨hu0.le, hu1⟩
  unfold stewart_theorem_identity at *
  rw [hg, geodesic_distance_property x y ht, h] at h2
  exact le_antisymm (convex_combination_distance_bound_convex_geometry_busemann_2 x y z ht) (le_of_mul_le_mul_left (by linarith) hu0)

theorem stewart_theorem_identity.all {z x y : X} {τ t : ℝ} (h : stewart_theorem_identity z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : stewart_theorem_identity z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.monotone_first hτ.1 hle ht.2
  · have hs := (h.symm (Ioo_subset_Icc_self hτ)).monotone_first (t := 1 - t) (by linarith [hτ.2])
      (by linarith) (by linarith [ht.1])
    simpa using hs.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma le_of_le_add_mul_t {N E K : ℝ} (h : ∀ t ∈ Ioc (0:ℝ) 1, N ≤ E + t * K) : N ≤ E := by
  refine ge_of_tendsto (?_ : Tendsto (fun t : ℝ => E + t * K) (𝓝[>] 0) (𝓝 E)) ?_
  · exact ((by fun_prop : Continuous fun t : ℝ => E + t * K).tendsto' 0 E (by simp)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using h t ht

theorem half_in_open_unit_interval : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem stewart_theorem_identity.midpoint_symmetry {z x y : X} (h : stewart_theorem_identity z x y (1 / 2)) : stewart_theorem_identity y z x (1 / 2) := by
  unfold stewart_theorem_identity
  refine le_antisymm (convex_combination_distance_bound_convex_geometry_busemann_2 z x y half_in_unit_interval_geodesic_square_embedding) ?_
  apply le_of_le_add_mul_t (K := dist y (convex_comb_preserved z x (1 / 2)) * dist x y
    + (dist z y ^ 2 + 3 * dist x y ^ 2 - dist z x ^ 2) / 4)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  obtain ⟨p, hp⟩ : ∃ p, p = convex_comb_preserved x y t := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = convex_comb_preserved z p (1 / 2) := ⟨_, rfl⟩
  have hE : dist z p ^ 2
      = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
    hp ▸ h.all half_in_open_unit_interval ht'
  have hxp : dist x p = t * dist x y := hp ▸ geodesic_distance_property x y ht'
  have hX := convex_combination_distance_bound_convex_geometry_busemann_2 z p x half_in_unit_interval_geodesic_square_embedding
  have hL := convex_combination_distance_bound_convex_geometry_busemann_2 x y r ht'
  have hrp : dist r p = (1 - 1 / 2) * dist z p := hr ▸ geodesic_dist_to_endpoint z p half_in_unit_interval_geodesic_square_embedding
  have hrn : dist r (convex_comb_preserved z x (1 / 2)) ≤ 1 / 2 * dist p x := hr ▸ geodesic_lipschitz_in_second_arg_geodesic_segment_properties_3 z p x half_in_unit_interval_geodesic_square_embedding
  rw [← hp, hrp] at hL
  rw [← hr, hxp, dist_comm x z, dist_comm x r] at hX
  have h_dist_ineq : (1 - 1 / 2) * dist z y ^ 2 + 1 / 2 * ((1 - t) * dist x y) ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist z p ^ 2 ≤ dist y r ^ 2 := by
    refine le_of_mul_le_mul_left ?_ ht.1
    rw [dist_comm r y] at hL
    nlinarith [hL, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 ht.2), hE]
  have distance_triangle_ineq : dist y r ≤ dist y (convex_comb_preserved z x (1 / 2)) + 1 / 2 * (t * dist x y) := by
    linarith [dist_triangle y (convex_comb_preserved z x (1 / 2)) r, dist_comm r (convex_comb_preserved z x (1 / 2)), dist_comm p x]
  rw [dist_comm y z, dist_comm y x]
  nlinarith [pow_le_pow_left₀ dist_nonneg distance_triangle_ineq 2, h_dist_ineq, hE]

theorem stewart_theorem_identity.relation_swap_all_params {z x y : X} {τ t : ℝ} (h : stewart_theorem_identity z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : stewart_theorem_identity y z x t :=
  (h.all hτ half_in_unit_interval_geodesic_square_embedding).midpoint_symmetry.all half_in_open_unit_interval ht

theorem dist_sq_interpolation_formula {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : stewart_theorem_identity z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (convex_comb_preserved z x s) (convex_comb_preserved z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have pfaffian_as_determinant_of_submatrix : s / 2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg : convex_comb_preserved z (convex_comb_preserved z x s) (1 / 2) = convex_comb_preserved z x (s / 2) := by
    simpa [geodesic_at_zero_is_x, div_eq_inv_mul] using
      geodesic_of_geodesics_geodesic_segment_properties_3 z x (r := 0) ⟨le_rfl, zero_le_one⟩ hs half_in_unit_interval_geodesic_square_embedding
  have e2 : dist y (convex_comb_preserved z x s) ^ 2 = _ := h.relation_swap_all_params hτ hs
  have hA : stewart_theorem_identity y z (convex_comb_preserved z x s) (1 / 2) := by
    have e1 : dist y (convex_comb_preserved z x (s / 2)) ^ 2 = _ := h.relation_swap_all_params hτ pfaffian_as_determinant_of_submatrix
    unfold stewart_theorem_identity
    rw [hg, e1, e2, geodesic_distance_property z x hs]
    ring
  have hR : dist (convex_comb_preserved z x s) (convex_comb_preserved y z (1 - t)) ^ 2 = _ :=
    hA.relation_swap_all_params half_in_open_unit_interval ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [geodesic_symmetry_geodesic_segment_properties_3 z y ht, hR, dist_comm (convex_comb_preserved z x s) y, e2, dist_comm (convex_comb_preserved z x s) z,
    geodesic_distance_property z x hs, dist_comm y z, dist_comm y x]
  ring

end entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
