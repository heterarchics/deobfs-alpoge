module

public import Proofs.flat_metric_approximation
import Proofs.support_function_norm_bounds
import Proofs.support_function_extremal

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace Flat
open indexed_norm_entropy_fiber indexed_norm_entropy_fiber.support_function_geometry approximation_lower_bounds.support_function_variation Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem support_eq_range (y : V → euclidean_plane) : eval_subst_valuation y = mean_width (Set.range y) := by
  simp only [eval_subst_valuation, mean_width, support_of_range_formula]

private theorem support_negated_shift_pi (y : V → euclidean_plane) (θ : ℝ) :
    support_function_set (Set.range fun v => -y v) θ = support_function_set (Set.range y) (θ + π) := by
  have h : ∀ v, support_function_theta θ (-y v) = support_function_theta (θ + π) (y v) := fun v => by
    rw [shift_pi, ← zero_sub, sub_support_function_geometry, zero_support_function_geometry, zero_sub]
  exact le_antisymm (support_of_range_le_uniform_bound fun v => h v ▸ support_le_sup_of_range y v _)
    (support_of_range_le_uniform_bound fun v => h v ▸ support_le_sup_of_range (fun v => -y v) v θ)

theorem support_negation_invariant (y : V → euclidean_plane) : eval_subst_valuation (fun v => -y v) = eval_subst_valuation y := by
  have h := width_via_support_function_halves (range_is_bounded y) π
  have hc := support_of_range_continuous y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [support_eq_range, support_eq_range, mean_width]
  simp only [support_negated_shift_pi]
  rw [intervalIntegral.integral_comp_add_right (support_function_set (Set.range y)), zero_add,
    show 2 * π + π = π + π + π by ring, ← h]
  ring

private noncomputable def perturbed_point (y : V → euclidean_plane) (δ : ℝ) (q : V × Bool × Bool) : euclidean_plane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem perturbed_support_lower_bound (y : V → euclidean_plane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    support_function_theta θ (y v) + δ ≤ support_function_set (Set.range (perturbed_point y δ)) θ := by
  refine le_trans ?_ (support_le_sup_of_range (perturbed_point y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs : ∀ x : ℝ, (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := fun x => by
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ |cos θ| + |sin θ| := by
    have h1 : cos θ ^ 2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2 : sin θ ^ 2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [perturbed_point, add_support_function_geometry, basis_pair_support_function_geometry, habs, habs]
  linarith [mul_le_mul_of_nonneg_left house_one_le_one_house_function_and_theta_polynomials hδ]

private theorem support_perturbation_upper_bound (y : V → euclidean_plane) {δ : ℝ} (hδ : 0 ≤ δ) :
    mean_width (Set.range (perturbed_point y δ)) ≤ mean_width (Set.range y) + π * (2 * δ) := by
  have hle : ∀ (b : Bool) (x : ℝ), |x| ≤ 1 → (if b then δ else -δ) * x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine width_perturbation_bound (range_is_bounded _) (range_is_bounded y) 0 _ fun θ => support_of_range_le_uniform_bound fun q => ?_
  rw [perturbed_point, add_support_function_geometry, basis_pair_support_function_geometry, zero_support_function_geometry]
  linarith [support_le_sup_of_range y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]

theorem polygonal_approximation_convex_hull (y : V → euclidean_plane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → euclidean_plane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (eval_subst_valuation y + ε) := by
  have hδ : 0 < ε / (2 * π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, h_homogeneous_2, box_extension_bound⟩ := approximation_path_existence (perturbed_point y (ε / (2 * π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine support_function_convex_hull_membership ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := box_extension_bound θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [perturbed_support_lower_bound y hδ.le v θ]⟩
  · have h1 := norm_bound_via_support_function_support_function_variation_2 (range_is_bounded _) h_homogeneous_2
    have h2 := support_perturbation_upper_bound y hδ.le
    rw [show π * (2 * (ε / (2 * π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_ + 1)), dist_eq_norm (p (_ + 1))]
    rw [hclosed, dist_self, support_eq_range]
    linarith

private theorem support_midpoint_identity (y : V → euclidean_plane) (θ : ℝ) : ∃ q : V × V,
    support_function_set (Set.range y) θ + support_function_set (Set.range y) (θ + π) = 2 * support_function_theta θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := exists_periodic_extremal_path y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, boolean_component_weight⟩ := (hP (θ + π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).extremal_value_equals_sup, (hP (θ + π)).extremal_value_equals_sup, ← hu, ← boolean_component_weight, shift_pi, midpoint_eq_smul_add, smul_support_function_geometry,
    ← sub_eq_add_neg (y u), sub_support_function_geometry, invOf_eq_inv]
  ring

omit [Fintype V] [Nonempty V] in
private theorem signed_sum_projection_bound {n : ℕ} (e : Fin n → euclidean_plane) (b : Fin n → Bool) (θ : ℝ) :
    4 * support_function_theta θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |support_function_theta θ (e i)| := by
  have hsum : ∀ f : Fin n → euclidean_plane, support_function_theta θ (∑ i, f i) = ∑ i, support_function_theta θ (f i) := fun f =>
    map_sum (⟨⟨support_function_theta θ, zero_support_function_geometry θ⟩, add_support_function_geometry θ⟩ : euclidean_plane →+ ℝ) f univ
  rw [neg_add_eq_sub, sub_support_function_geometry, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [smul_support_function_geometry, smul_support_function_geometry]
    linarith [le_abs_self (support_function_theta θ (e i))]
  · rw [smul_support_function_geometry, zero_support_function_geometry]
    linarith [neg_le_abs (support_function_theta θ (e i))]

theorem subset_sum_convex_hull_approximation (y : V → euclidean_plane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (c : euclidean_plane) (s : Fin n → euclidean_plane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ eval_subst_valuation y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, h_homogeneous_2, box_extension_bound⟩ := approximation_path_existence y (div_pos hε pi_pos)
  let e : ℕ → euclidean_plane := fun i => p (i + 1) - p i
  refine ⟨n, -(∑ i : Fin n, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine support_function_convex_hull_membership (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := support_midpoint_identity y θ
    have h1 := signed_sum_projection_bound (fun i : Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |support_function_theta θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [h_homogeneous_2 θ]⟩
  · have hlen := support_function_lower_bound_norm (range_is_bounded y) (n := n) (e := e) (δ := 4 * (ε / π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := box_extension_bound φ
      obtain ⟨j, hj, h2⟩ := box_extension_bound (φ + π)
      have h3 := cyclic_total_variation_bound_support_function_variation_2 (fun i => support_function_theta φ (p i)) (congrArg _ hclosed) hi hj
      rw [shift_pi] at h2
      simp only [e, sub_support_function_geometry]
      linarith [le_abs_self (support_function_theta φ (p i) - support_function_theta φ (p j))]
    rw [show π * (4 * (ε / π)) / 2 = 2 * ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), support_eq_range]
    linarith

end Flat

end entropy_decomposition_determinant
