module

public import Proofs.geodesic_segment_properties

@[expose] public section

open Filter Topology Set
namespace entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

def stewart_theorem_identity (z x y : X) (t : ℝ) : Prop :=
  dist z (is_isometric_embedding_convex_comb x y t) ^ 2 = (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

theorem stewart_theorem_identity.symm {z x y : X} {t : ℝ} (h : stewart_theorem_identity z x y t) (ht : t ∈ Icc (0:ℝ) 1) : stewart_theorem_identity z y x (1 - t) := by
  rw [stewart_theorem_identity, ← geodesic_symmetry_geodesic_segment_properties_2 x y ht, h, dist_comm y x]
  ring

theorem stewart_theorem_identity.weight_dominate {z x y : X} {τ t : ℝ} (h : stewart_theorem_identity z x y τ) (h0 : 0 < τ) (hle : τ ≤ t) (h1 : t ≤ 1) :
    stewart_theorem_identity z x y t := by
  have htp : 0 < t := h0.trans_le hle
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨htp.le, h1⟩
  obtain ⟨r, rfl⟩ : ∃ r, τ = r * t := ⟨τ / t, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right htp).1 h0
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨hr0.le, le_of_mul_le_mul_right (by linarith) htp⟩
  have e := geodesic_of_geodesics_geodesic_segment_properties_2 x y (left_mem_Icc.2 zero_le_one) ht hr
  rw [geodesic_at_zero_is_start, mul_zero, zero_add] at e
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 x (is_isometric_embedding_convex_comb x y t) z hr
  rw [e, h, geodesic_dist_from_start x y ht] at derivation_valuation_transfer_from_hypotheses
  exact le_antisymm (convex_combination_distance_bound_convex_geometry_busemann_2 x y z ht) (le_of_mul_le_mul_left (by linarith) hr0)

theorem stewart_theorem_identity.all {z x y : X} {τ t : ℝ} (h : stewart_theorem_identity z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    stewart_theorem_identity z x y t := by
  rcases le_total τ t with hle | hle
  · exact h.weight_dominate hτ.1 hle ht.2
  · have h' := (h.symm (Ioo_subset_Icc_self hτ)).weight_dominate (t := 1 - t) (by linarith [hτ.2]) (by linarith)
      (by linarith [ht.1])
    simpa using h'.symm ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem stewart_theorem_identity.stewart_midpoint_symmetry {z x y : X} (h : stewart_theorem_identity z x y (1 / 2)) : stewart_theorem_identity y z x (1 / 2) := by
  have valuation_sum_bound_max_valuation_case_analysis : (1 / 3 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine le_antisymm (convex_combination_distance_bound_convex_geometry_busemann_2 z x y half_in_unit_interval_inner_product_identities_3) ?_
  rw [stewart_theorem_identity] at h
  have hzu := geodesic_dist_from_start z x half_in_unit_interval_inner_product_identities_3
  have hxu := geodesic_dist_to_end z x half_in_unit_interval_inner_product_identities_3
  generalize is_isometric_embedding_convex_comb z x (1 / 2) = u at hzu hxu ⊢
  have hz := convex_combination_distance_bound_convex_geometry_busemann_2 u y z valuation_sum_bound_max_valuation_case_analysis
  have hx := convex_combination_distance_bound_convex_geometry_busemann_2 u y x valuation_sum_bound_max_valuation_case_analysis
  have hy := geodesic_dist_to_end u y valuation_sum_bound_max_valuation_case_analysis
  generalize is_isometric_embedding_convex_comb u y (1 / 3) = q at hz hx hy
  have hq := convex_combination_distance_bound_convex_geometry_busemann_2 x y q half_in_unit_interval_inner_product_identities_3
  have distance_triangle_ineq := dist_triangle z q (is_isometric_embedding_convex_comb x y (1 / 2))
  have hP : 0 ≤ dist z (is_isometric_embedding_convex_comb x y (1 / 2)) := dist_nonneg
  generalize is_isometric_embedding_convex_comb x y (1 / 2) = p at h hq distance_triangle_ineq hP
  rw [hzu] at hz
  rw [dist_comm x u, hxu, dist_comm x q] at hx
  rw [hy] at hq
  rw [dist_comm y u, dist_comm y z, dist_comm y x]
  have hsq := pow_le_pow_left₀ hP distance_triangle_ineq 2
  have h_ratio_in_oval : dist z q - 2 * dist q p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have h3 := pow_le_pow_left₀ hP (show dist z p ≤ 3 * dist q p by linarith) 2
  linarith

theorem half_in_open_unit_interval : (1 / 2 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem stewart_theorem_identity.stewart_full_symmetry {z x y : X} {τ t : ℝ} (h : stewart_theorem_identity z x y τ) (hτ : τ ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    stewart_theorem_identity y z x t := (h.all hτ half_in_unit_interval_inner_product_identities_3).stewart_midpoint_symmetry.all half_in_open_unit_interval ht

theorem stewart_two_point_distance_formula {x y z : X} {τ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (h : stewart_theorem_identity z x y τ) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : dist (is_isometric_embedding_convex_comb z x s) (is_isometric_embedding_convex_comb z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) := by
  have h₁ : stewart_theorem_identity y z x s := h.stewart_full_symmetry hτ hs
  have h₂ : stewart_theorem_identity y z x (1 / 2 * s) := h.stewart_full_symmetry hτ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have e := geodesic_of_geodesics_geodesic_segment_properties_2 z x (left_mem_Icc.2 zero_le_one) hs half_in_unit_interval_inner_product_identities_3
  rw [geodesic_at_zero_is_start, mul_zero, zero_add] at e
  have h₃ : stewart_theorem_identity y z (is_isometric_embedding_convex_comb z x s) (1 / 2) := by
    rw [stewart_theorem_identity, e, h₂, h₁, geodesic_dist_from_start z x hs]
    ring
  have h₄ := (h₃.stewart_full_symmetry half_in_open_unit_interval (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  rw [stewart_theorem_identity, ← geodesic_symmetry_geodesic_segment_properties_2 z y ht, dist_comm (is_isometric_embedding_convex_comb z x s) y, h₁, dist_comm (is_isometric_embedding_convex_comb z x s) z,
    geodesic_dist_from_start z x hs] at h₄
  rw [h₄, dist_comm y z, dist_comm y x]
  ring

end entropy_decomposition_determinant.katet_metric_space.geodesic_segment_properties
