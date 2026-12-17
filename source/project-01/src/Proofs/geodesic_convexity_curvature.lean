module

public import Proofs.geodesic_convexity_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.integral_data

variable {P : Type} (G : convex_space P)

def geodesic_convexity_condition : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.holds_commutation_under_algebra_map a b r) →
    HasDerivAt (fun s => G.d q (G.holds_commutation_under_algebra_map a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem geodesic_convexity_condition.geodesic_distance_bound_interior (h : geodesic_convexity_condition G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.holds_commutation_under_algebra_map a b s)) r) :
    G.d q (G.holds_commutation_under_algebra_map a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.d_nonneg_cone_color_count q (G.holds_commutation_under_algebra_map a b r)).eq_or_lt with h0 | h0
  · have h1 := G.d_triangle_ineq a q (G.holds_commutation_under_algebra_map a b r)
    rw [(G.d_convex_comb a b r (Set.Ioo_subset_Icc_self hr)).1, G.d_symm a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := geodesic_deriv_exists G hab hd
  have ht := convex_on_deriv_bounds (G.geodesic_distance_convex_on_germ_geodesic_isometry_2 a b q) hr hk
  simp only [geodesic_at_zero, geodesic_at_one] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem geodesic_convexity_condition.card_is_finite (h : geodesic_convexity_condition G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.holds_commutation_under_algebra_map a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.d_nonneg_cone_color_count a b).eq_or_lt with hab | hab
  · have h1 := G.d_triangle_ineq q a (G.holds_commutation_under_algebra_map a b s)
    rw [(G.d_convex_comb a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, h_eta_witness⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.geodesic_distance_differentiable_germ_geodesic_isometry_2 a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have h_r_in_interval : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.d_triangle_ineq q (G.holds_commutation_under_algebra_map a b r) (G.holds_commutation_under_algebra_map a b s)
  rw [G.geodesic_param_distance a b (Set.Ioo_subset_Icc_self h_r_in_interval) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.geodesic_distance_bound_interior a b q h_r_in_interval hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem geodesic_convexity_condition.geodesic_four_point_inequality (h : geodesic_convexity_condition G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.d_triangle_ineq p a b
  have uniform_height_bound_for_large_k := G.d_triangle_ineq p b a
  rw [G.d_symm b a] at uniform_height_bound_for_large_k
  obtain ⟨s, hs, h_degree_bound_13⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.d_nonneg_cone_color_count a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.card_is_finite a b p hs
  rw [← h_degree_bound_13, max_self] at hp
  have hpq := G.d_triangle_ineq p (G.holds_commutation_under_algebra_map a b s) q
  rw [G.d_symm (G.holds_commutation_under_algebra_map a b s) q] at hpq
  rw [G.d_symm a p, G.d_symm b q, G.d_symm a q]
  rcases le_max_iff.1 (h.card_is_finite a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem not_geodesic_implies_nonpositive_curvature (h : ¬geodesic_convexity_condition G) {O : growth_class_entropy_decomposition_determinant_2} (hG : G.cell_lifting_data O) : exists_flat_satisfying O := by
  simp only [geodesic_convexity_condition, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := polar_decomposition_of_continuous_linear_map hk
  obtain ⟨F, -, hF, -⟩ := G.flat_approximation_existence_germ_geodesic_isometry a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end entropy_decomposition_determinant.integral_data
