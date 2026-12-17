module

public import Proofs.geodesic_convexity

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def bregman_divergence_proxy (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem busemann_limit_equals_value {n : X} {b : ℝ} (h : Tendsto (bregman_divergence_proxy γ n) atTop (𝓝 b)) : eval_right_branch γ n = b := h.limUnder_eq

theorem busemann_isometry_invariant_convex_geometry_busemann_2 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    eval_right_branch (fun t => g (γ t)) (g n) = eval_right_branch γ n := by
  simp only [eval_right_branch, hg.dist_eq]

theorem constant_over_t_tendsto_zero (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem busemann_at_origin_is_zero (γ : ℝ≥0 → X) : eval_right_branch γ (γ 0) = 0 :=
  busemann_limit_equals_value (tendsto_const_nhds.congr fun t => by rw [bregman_divergence_proxy, sub_self, zero_div])

theorem constant_path_is_geodesic_convex_geometry_busemann_2 (p : X) : lipschitz_path (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem busemann_constant_path_zero_convex_geometry_busemann_2 (p n : X) : eval_right_branch (fun _ => p) n = 0 :=
  busemann_limit_equals_value ((constant_over_t_tendsto_zero (-dist n p ^ 2)).congr fun t => by simp [bregman_divergence_proxy])

theorem lipschitz_path.ghost_pair_boolean_flip_distance (h : lipschitz_path γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [katet_metric_space X]

theorem lipschitz_path.point_scaling_relation (h : lipschitz_path γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = holds_commutation_under_algebra_map (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.ghost_pair_boolean_flip_distance, h.ghost_pair_boolean_flip_distance, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem lipschitz_path.busemann_approx_antitone_convex_geometry_busemann_2 (h : lipschitz_path γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => bregman_divergence_proxy γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := convex_combination_distance_bound_convex_geometry_busemann_2 (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.point_scaling_relation hst ht, h.ghost_pair_boolean_flip_distance] at cn
  simp only [bregman_divergence_proxy, h.ghost_pair_boolean_flip_distance, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [katet_metric_space X] in
theorem lipschitz_path.busemann_approx_lower_bound_convex_geometry_busemann_2 (h : lipschitz_path γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ bregman_divergence_proxy γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have triangular_map := dist_triangle n (γ 0) (γ t)
  rw [h.ghost_pair_boolean_flip_distance] at triangular_map
  have sq := pow_le_pow_left₀ dist_nonneg triangular_map 2
  rw [bregman_divergence_proxy, h.ghost_pair_boolean_flip_distance, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem lipschitz_path.busemann_convergence_and_bound_convex_geometry_busemann_2 (h : lipschitz_path γ c) (n : X) : Tendsto (bregman_divergence_proxy γ n) atTop (𝓝 (eval_right_branch γ n)) ∧
    ∀ t, 0 < t → eval_right_branch γ n ≤ bregman_divergence_proxy γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => bregman_divergence_proxy γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.busemann_approx_antitone_convex_geometry_busemann_2 n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.busemann_approx_lower_bound_convex_geometry_busemann_2 n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (bregman_divergence_proxy γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (constant_over_t_tendsto_zero (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [busemann_limit_equals_value lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.busemann_approx_antitone_convex_geometry_busemann_2 n ht (ht.trans_le hs) hs

theorem lipschitz_path.busemann_convergence (h : lipschitz_path γ c) (n : X) : Tendsto (bregman_divergence_proxy γ n) atTop (𝓝 (eval_right_branch γ n)) :=
  (h.busemann_convergence_and_bound_convex_geometry_busemann_2 n).1

theorem lipschitz_path.busemann_endpoint_inequality_convex_geometry_busemann_2 (h : lipschitz_path γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * eval_right_branch γ n := by
  have := (h.busemann_convergence_and_bound_convex_geometry_busemann_2 n).2 1 one_pos
  rw [bregman_divergence_proxy, h.ghost_pair_boolean_flip_distance, NNReal.coe_one] at this
  linarith

theorem lipschitz_path.busemann_difference_bound (h : lipschitz_path γ c) (h' : lipschitz_path γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (eval_right_branch γ n - eval_right_branch γ' n) - (eval_right_branch γ n' - eval_right_branch γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.busemann_convergence n).sub (h'.busemann_convergence n)).sub
    ((h.busemann_convergence n').sub (h'.busemann_convergence n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := product_upper_set n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [bregman_divergence_proxy, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem lipschitz_path.busemann_absolute_difference_bound (h : lipschitz_path γ c) (h' : lipschitz_path γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(eval_right_branch γ n - eval_right_branch γ' n) - (eval_right_branch γ n' - eval_right_branch γ' n')| ≤ D * dist n n' := by
  have h₁ := h.busemann_difference_bound h' hD n n'
  have h₂ := h.busemann_difference_bound h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem lipschitz_path.busemann_lipschitz_convex_geometry_busemann_2 (h : lipschitz_path γ c) (n n' : X) : |eval_right_branch γ n - eval_right_branch γ n'| ≤ c * dist n n' := by
  simpa only [busemann_constant_path_zero_convex_geometry_busemann_2, sub_zero] using h.busemann_absolute_difference_bound (constant_path_is_geodesic_convex_geometry_busemann_2 (γ 0))
    (fun t => by rw [dist_comm, h.ghost_pair_boolean_flip_distance]) n n'

theorem lipschitz_path.continuous_of_path (h : lipschitz_path γ c) : Continuous (eval_right_branch γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.busemann_lipschitz_convex_geometry_busemann_2 n n').continuous

theorem lipschitz_path.scaling_property_of_path_functional (h : lipschitz_path γ c) (ξ : ℝ≥0) (n : X) : eval_right_branch (fun t => γ (t * ξ)) n = ξ * eval_right_branch γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, busemann_constant_path_zero_convex_geometry_busemann_2, NNReal.coe_zero, zero_mul]
  have neg_varpi_le_xi : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const neg_varpi_le_xi
  refine busemann_limit_equals_value ((((h.busemann_convergence n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [bregman_divergence_proxy, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end katet_metric_space
end entropy_decomposition_determinant
