module

public import Proofs.flat_metric_approximation
import Proofs.support_function_bounds
import Proofs.support_function_variation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace Flat
open indexed_norm_entropy_fiber indexed_norm_entropy_fiber.support_function_geometry approximation_lower_bounds.support_function_variation Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem flat_norm_eq_range_norm (y : V → euclidean_plane) : eval_subst_valuation y = mean_width (Set.range y) := by
  simp [eval_subst_valuation, mean_width, support_function_range_formula]

theorem flat_norm_neg_invariant (y : V → euclidean_plane) : eval_subst_valuation (fun v => -y v) = eval_subst_valuation y := by
  have h θ : support_function_set (Set.range fun v => -y v) θ = support_function_set (Set.range y) (θ + π) := by
    simp [support_function_range_formula, cos_add_pi, sin_add_pi]
  rw [flat_norm_eq_range_norm, flat_norm_eq_range_norm, mean_width, mean_width]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (support_function_set (Set.range y)), zero_add, add_comm (2 * π),
    (support_function_of_set_periodic _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def perturbed_point (y : V → euclidean_plane) (δ : ℝ) (q : V × Bool × Bool) : euclidean_plane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem flat_support_function_lower_bound (y : V → euclidean_plane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    support_function_theta θ (y v) + δ ≤ support_function_set (Set.range (perturbed_point y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := support_function_ge_support_point (perturbed_point y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [perturbed_point, add_support_function_geometry, support_function_of_interval, key] at this
  nlinarith

private theorem flat_norm_perturbation_bound (y : V → euclidean_plane) {δ : ℝ} (hδ : 0 ≤ δ) :
    mean_width (Set.range (perturbed_point y δ)) ≤ mean_width (Set.range y) + π * (2 * δ) := by
  refine support_function_bound_by_translation (range_isBounded _) (range_isBounded y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine support_function_le_of_pointwise_bound fun q => ?_
  simp only [perturbed_point, add_support_function_geometry, support_function_of_interval, support_function_at_zero]
  linarith [support_function_ge_support_point y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem flat_polygonal_approximation (y : V → euclidean_plane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → euclidean_plane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (eval_subst_valuation y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, h_homogeneous, box_extension_bound⟩ :=
    polygonal_approximation_existence (perturbed_point y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine supporting_hyperplane_convex_hull ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := box_extension_bound θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [flat_support_function_lower_bound y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, flat_norm_eq_range_norm, hs]
    linarith [flat_norm_perturbation_bound y hδ, norm_bound_via_support_function_support_function_variation_3 (range_isBounded _) h_homogeneous]

private theorem flat_support_function_midpoint_decomposition (y : V → euclidean_plane) (θ : ℝ) : ∃ q : V × V,
    support_function_set (Set.range y) θ + support_function_set (Set.range y) (θ + π) =
      2 * support_function_theta θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_new_index_pair y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).pos_image_theta_eq_pos_s_theta, (hP (θ + π)).pos_image_theta_eq_pos_s_theta, ← hu, ← hw, shift_pi]
  simp [support_function_theta, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem flat_signed_sum_bound {n : ℕ} (e : Fin n → euclidean_plane) (b : Fin n → Bool) (θ : ℝ) :
    4 * support_function_theta θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |support_function_theta θ (e i)| := by
  let L : euclidean_plane →+ ℝ := AddMonoidHom.mk' (support_function_theta θ) (add_support_function_geometry θ)
  have hL (p : euclidean_plane) : support_function_theta θ p = L p := rfl
  have h (i : Fin n) : 4 * support_function_theta θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * support_function_theta θ ((1 / 4 : ℝ) • e i) ≤ |support_function_theta θ (e i)| := by
    split_ifs <;> simp only [smul_support_function_geometry, support_function_at_zero] <;>
      linarith [le_abs_self (support_function_theta θ (e i)), neg_le_abs (support_function_theta θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem flat_subset_cover_bound (y : V → euclidean_plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : euclidean_plane) (s : Fin n → euclidean_plane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      eval_subst_valuation y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, h_homogeneous, box_extension_bound⟩ := polygonal_approximation_existence y (by positivity : 0 < ε / π)
  set e : Fin n → euclidean_plane := fun i => p (i + 1) - p i
  have hsum (f : euclidean_plane → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine supporting_hyperplane_convex_hull (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := flat_support_function_midpoint_decomposition y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := flat_signed_sum_bound e b θ
    rw [hsum fun x => |support_function_theta θ x|] at this
    linarith [h_homogeneous θ]
  · have hw (φ : ℝ) : 2 * (support_function_set (Set.range y) φ + support_function_set (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |support_function_theta φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := box_extension_bound φ
      obtain ⟨j, hj, h2⟩ := box_extension_bound (φ + π)
      have := cyclic_total_variation_bound_support_function_variation_3 (fun k => support_function_theta φ (p k)) (congrArg (support_function_theta φ) hpn) hi hj
      simp only [← sub_support_function_geometry, shift_pi] at this h2
      linarith [le_abs_self (support_function_theta φ (p i - p j)), sub_support_function_geometry φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), flat_norm_eq_range_norm]
    norm_num
    linarith [support_function_lower_bound_support_function_variation (range_isBounded y) hw]

end Flat

end entropy_decomposition_determinant
