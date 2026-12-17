module

public import Proofs.convex_projection_geometry_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace katet_metric_space
variable {X : Type*} [MetricSpace X] [katet_metric_space X]

theorem one_over_n_plus_two_in_unit_interval (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩

theorem iterative_avg_succ (x : ℕ → X) (n : ℕ) :
    iterative_convex_combination x (n + 1) = convex_comb_preserved (iterative_convex_combination x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem prefix_agreement_implies_equal_nth {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    iterative_convex_combination x n = iterative_convex_combination y n := by
  induction n with
  | zero => simp [iterative_convex_combination, h 0 le_rfl]
  | succ n ih =>
    rw [iterative_avg_succ, iterative_avg_succ, ih (fun i hi => h i (by omega)), h (n + 1) le_rfl]

theorem recursive_bound_propagation (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := h.trans (by gcongr)
    _ = R / ((n + 1 : ℕ) + 1) := by
      push_cast
      field_simp
      ring

theorem convex_combination_distance_bound_convex_geometry_busemann_3 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (convex_comb_preserved s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 s u p hα
  rw [dist_comm p (convex_comb_preserved s u α), dist_comm p s, dist_comm p u] at derivation_valuation_transfer_from_hypotheses
  rw [dist_comm p u] at h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem fixed_points_mem (y : X) : closed_convex_nonempty (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := exists_fixed_point_near_orbit (G := G) y (∑ g : G, dist (g • y) y)
    (fun g => Finset.single_le_sum (f := fun g : G => dist (g • y) y)
      (fun _ _ => dist_nonneg) (Finset.mem_univ g))
  exact fixedPoints_is_compact ⟨p, MulAction.mem_fixedPoints.2 hp⟩

theorem dist_group_action_preserves_projection_distance (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← MulAction.mem_fixedPoints.1 (proj_mem (fixed_points_mem (G := G) y) y) g]
  exact _root_.dist_smul g _ _

theorem sum_dist_sq_lower_bound (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hb := weighted_barycenter_optimality Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [hc.ne']) s
  rw [uniform_barycenter_is_fixed_point_projection] at hb
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_group_action_preserves_projection_distance,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, one_div] at hb
  rwa [mul_inv_cancel_left₀ hc.ne', ← div_eq_inv_mul, le_div_iff₀' hc] at hb

theorem convex_combination_dist_sq_bound (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (convex_comb_preserved s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have hsum := Finset.sum_le_sum (s := .univ) fun (g : G) _ =>
    convex_combination_distance_bound_convex_geometry_busemann_2 s (g • y) (proj (MulAction.fixedPoints G X) y) hα
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), dist_group_action_preserves_projection_distance,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  nlinarith [mul_le_mul_of_nonneg_left (sum_dist_sq_lower_bound (G := G) y s)
    (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

def iterative_avg_group_orbit (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  iterative_convex_combination (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem snoc_averaging_recurrence (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    iterative_avg_group_orbit y (Fin.snoc g a : Fin (n + 2) → G) = convex_comb_preserved (iterative_avg_group_orbit y g) (a • y) (1 / (n + 2)) := by
  rw [iterative_avg_group_orbit, iterative_avg_group_orbit, iterative_avg_succ]
  congr 1
  · exact prefix_agreement_implies_equal_nth _ fun i hi => by
      simp [Fin.snoc, show i < n + 1 by omega, show i ≤ n + 1 by omega]
  · simp [Fin.snoc]

theorem sum_averaging_dist_sq_bound (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (iterative_avg_group_orbit y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤
        dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [iterative_avg_group_orbit, iterative_convex_combination, dist_group_action_preserves_projection_distance, hc.ne']
  | succ n ih =>
    refine recursive_bound_propagation n ih ?_
    have hS := Finset.sum_le_sum (s := .univ) fun (g : Fin (n + 1) → G) _ =>
      convex_combination_dist_sq_bound (G := G) y (iterative_avg_group_orbit y g) (one_over_n_plus_two_in_unit_interval n)
    simp only [← snoc_averaging_recurrence] at hS
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right,
      div_le_iff₀ (by positivity)]
    refine hS.trans (le_of_eq ?_)
    simp [← Finset.mul_sum, Finset.sum_add_distrib]
    field_simp
    ring

end Orbit
end katet_metric_space
end entropy_decomposition_determinant
