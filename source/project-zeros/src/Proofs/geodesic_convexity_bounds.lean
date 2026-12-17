module

public import Proofs.geodesic_convexity_bounds_2

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.integral_data

variable {P : Type} (G : convex_space P)

def geodesic_convexity_condition : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.convex_comb_preserved a b r) →
    HasDerivAt (fun s => G.d q (G.convex_comb_preserved a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem geodesic_convexity_condition.convexity_distance_interior_bound (h : geodesic_convexity_condition G) (a b q : P) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.convex_comb_preserved a b s)) r) :
    G.d q (G.convex_comb_preserved a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.convex_comb_preserved a b r) = 0
  · have := (G.d_convex_comb a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.distance_triangle_inequality_entropy_valuation_growth a q (G.convex_comb_preserved a b r)
    exact le_max_of_le_left (by linarith [G.distance_symmetric_cone_color_count a q])
  obtain ⟨k, hk⟩ := mean_value_theorem_interval G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.d_is_nonneg _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := convex_function_endpoint_inequalities (G.geodesic_distance_convexity a b q) hr hk
  simp only [geodesic_zero_endpoint, geodesic_distance_at_one] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    exact le_max_of_le_left (by linarith)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    exact le_max_of_le_right (by linarith)

theorem geodesic_convexity_condition.card_fin_m_fintype (h : geodesic_convexity_condition G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.convex_comb_preserved a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.d_is_nonneg a b).eq_or_lt with hab | hab
  · have := (G.d_convex_comb a b s hs).1
    have : s * G.d a b = 0 := by rw [← hab, mul_zero]
    exact le_max_of_le_left (by linarith [G.distance_triangle_inequality_entropy_valuation_growth q a (G.convex_comb_preserved a b s)])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, h_cc_nonzero, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.geodesic_distance_differentiable_germ_geodesic_isometry_3 a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
    (min_le_left _ _)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have group_action_jet_smoothness := h.convexity_distance_interior_bound a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.distance_triangle_inequality_entropy_valuation_growth q (G.convex_comb_preserved a b r) (G.convex_comb_preserved a b s)
  rw [G.geodesic_distance_formula_germ_geodesic_isometry a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  rw [← sub_le_iff_le_add, le_max_iff]
  rcases le_max_iff.1 group_action_jet_smoothness with h5 | h5 <;> [left; right] <;> linarith

theorem geodesic_convexity_condition.convexity_four_point_inequality (h : geodesic_convexity_condition G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.distance_symmetric_cone_color_count p a
  have := G.distance_symmetric_cone_color_count q a
  have := G.distance_symmetric_cone_color_count q b
  have := G.distance_symmetric_cone_color_count b a
  rcases (G.d_is_nonneg a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.distance_triangle_inequality_entropy_valuation_growth p a q, G.distance_triangle_inequality_entropy_valuation_growth p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have h_sym_in_implies : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.distance_triangle_inequality_entropy_valuation_growth p a b]),
      le_of_mul_le_mul_right (by linarith [G.distance_triangle_inequality_entropy_valuation_growth p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.card_fin_m_fintype a b p h_sym_in_implies).trans (max_le le_rfl (by linarith))
  have hq := h.card_fin_m_fintype a b q h_sym_in_implies
  have := G.distance_triangle_inequality_entropy_valuation_growth p (G.convex_comb_preserved a b s) q
  have := G.distance_symmetric_cone_color_count (G.convex_comb_preserved a b s) q
  rcases le_max_iff.1 hq with h1 | h1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem non_convex_implies_nonempty_boundary (h : ¬geodesic_convexity_condition G) {O : growth_class_entropy_decomposition_determinant_3} (hG : G.valuation_ordering_property O) : exists_flat_satisfying O := by
  unfold geodesic_convexity_condition at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := continuous_linear_map_polar_form hk
  obtain ⟨F, -, hF, -⟩ := G.flat_approximation_bound_germ_geodesic_isometry a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end entropy_decomposition_determinant.integral_data
