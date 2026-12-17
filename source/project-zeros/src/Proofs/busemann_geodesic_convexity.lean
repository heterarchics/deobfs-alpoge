module

public import Proofs.geodesic_convexity_inequality

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def busemann_approx (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem busemann_limit_eq {n : X} {b : ℝ} (h : Tendsto (busemann_approx γ n) atTop (𝓝 b)) : eval_right_branch γ n = b :=
  h.limUnder_eq

theorem busemann_isometry_invariant_convex_geometry_busemann_3 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    eval_right_branch (fun t => g (γ t)) (g n) = eval_right_branch γ n := by
  simp only [eval_right_branch, hg.dist_eq]

theorem const_over_t_tendsto_zero (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem busemann_at_origin_zero (γ : ℝ≥0 → X) : eval_right_branch γ (γ 0) = 0 := by
  apply busemann_limit_eq
  have e : busemann_approx γ (γ 0) = fun _ => 0 := by funext t; simp [busemann_approx]
  rw [e]
  exact tendsto_const_nhds

theorem constant_path_is_geodesic_convex_geometry_busemann_3 (p : X) : lipschitz_path (fun _ => p) 0 := by
  intro s t; simp

theorem busemann_constant_path_zero_convex_geometry_busemann_3 (p n : X) : eval_right_branch (fun _ => p) n = 0 := by
  apply busemann_limit_eq
  convert const_over_t_tendsto_zero (-(dist n p ^ 2)) using 1
  funext t; simp [busemann_approx, neg_div]

theorem lipschitz_path.boolean_flip_distance (h : lipschitz_path γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem lipschitz_path.geodesic_speed_nonneg (h : lipschitz_path γ c) : 0 ≤ c := by
  have h1 := h.boolean_flip_distance 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [katet_metric_space X]

theorem lipschitz_path.geodesic_interpolation_convex_geometry_busemann_3 (h : lipschitz_path γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = convex_comb_preserved (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply geodesic_uniqueness ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.boolean_flip_distance, h.boolean_flip_distance]; apply le_of_eq; field_simp
  · rw [hd, h.boolean_flip_distance]; apply le_of_eq; field_simp

theorem lipschitz_path.busemann_approx_antitone_convex_geometry_busemann_3 (h : lipschitz_path γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.geodesic_interpolation_convex_geometry_busemann_3 hst ht, h.boolean_flip_distance] at derivation_valuation_transfer_from_hypotheses
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at derivation_valuation_transfer_from_hypotheses
  have slice_membership : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [busemann_approx, h.boolean_flip_distance]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), slice_membership]
  nlinarith [mul_le_mul_of_nonneg_left derivation_valuation_transfer_from_hypotheses ht'.le]

omit [katet_metric_space X] in
theorem lipschitz_path.busemann_approx_lower_bound_convex_geometry_busemann_3 (h : lipschitz_path γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.geodesic_speed_nonneg
  have distance_triangle_ineq : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.boolean_flip_distance])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [busemann_approx, h.boolean_flip_distance]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul distance_triangle_ineq distance_triangle_ineq h0 (by positivity)]

theorem lipschitz_path.busemann_convergence_and_bound_convex_geometry_busemann_3 (h : lipschitz_path γ c) (n : X) :
    Tendsto (busemann_approx γ n) atTop (𝓝 (eval_right_branch γ n)) ∧
    ∀ t, 0 < t → eval_right_branch γ n ≤ busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.busemann_approx_lower_bound_convex_geometry_busemann_3 n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => busemann_approx γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.busemann_approx_antitone_convex_geometry_busemann_3 n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (busemann_approx γ n) atTop (𝓝 L) := by
    have := hF.sub (const_over_t_tendsto_zero (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [busemann_limit_eq hQ]
  exact ⟨hQ, hle⟩

theorem lipschitz_path.busemann_convergence (h : lipschitz_path γ c) (n : X) : Tendsto (busemann_approx γ n) atTop (𝓝 (eval_right_branch γ n)) :=
  (h.busemann_convergence_and_bound_convex_geometry_busemann_3 n).1

theorem lipschitz_path.busemann_endpoint_inequality_convex_geometry_busemann_3 (h : lipschitz_path γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * eval_right_branch γ n := by
  have := (h.busemann_convergence_and_bound_convex_geometry_busemann_3 n).2 1 one_pos
  simp only [busemann_approx, h.boolean_flip_distance, NNReal.coe_one, mul_one] at this
  linarith

theorem lipschitz_path.busemann_lipschitz_one_sided (h : lipschitz_path γ c) (h' : lipschitz_path γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (eval_right_branch γ n - eval_right_branch γ' n) - (eval_right_branch γ n' - eval_right_branch γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.busemann_convergence n).sub (h'.busemann_convergence n)).sub
    ((h.busemann_convergence n').sub (h'.busemann_convergence n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := product_upper_set n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [busemann_approx]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem lipschitz_path.busemann_lipschitz_convex_geometry_busemann_3 (h : lipschitz_path γ c) (h' : lipschitz_path γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(eval_right_branch γ n - eval_right_branch γ' n) - (eval_right_branch γ n' - eval_right_branch γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.busemann_lipschitz_one_sided h' hD n n', ?_⟩
  rw [dist_comm]; exact h.busemann_lipschitz_one_sided h' hD n' n

theorem lipschitz_path.lipschitz_bound_convex_geometry_busemann (h : lipschitz_path γ c) (n n' : X) : |eval_right_branch γ n - eval_right_branch γ n'| ≤ c * dist n n' := by
  have := h.busemann_lipschitz_convex_geometry_busemann_3 (constant_path_is_geodesic_convex_geometry_busemann_3 (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.boolean_flip_distance t).le) n n'
  simpa [busemann_constant_path_zero_convex_geometry_busemann_3] using this

theorem lipschitz_path.lipschitz_implies_continuous_convex_geometry_busemann (h : lipschitz_path γ c) : Continuous (eval_right_branch γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.geodesic_speed_nonneg⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.lipschitz_bound_convex_geometry_busemann n n').continuous

theorem lipschitz_path.lipschitz_scaling (h : lipschitz_path γ c) (ξ : ℝ≥0) (n : X) :
    eval_right_branch (fun t => γ (t * ξ)) n = ξ * eval_right_branch γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [busemann_constant_path_zero_convex_geometry_busemann_3]
  · apply busemann_limit_eq
    have neg_varpi_le_xi : (0:ℝ) < ξ := hξ
    refine (((h.busemann_convergence n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, busemann_approx, zero_mul, NNReal.coe_mul]
    field_simp

end katet_metric_space
end entropy_decomposition_determinant
