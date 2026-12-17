module

public import Proofs.convex_average_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace spectral_character_approximation.modular_action_structure.convex_average_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.katet_metric_space

variable {X : Type*} [MetricSpace X] [katet_metric_space X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem closed_ball_is_closed (x : X) {r : ℝ} (hr : 0 ≤ r) : closed_convex_nonempty (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := convex_combination_distance_bound_convex_geometry_busemann_2 p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have norm_inv_two_rat_le_one : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have height_of_finite_family_nonneg : 0 ≤ t := ht.1
    have height_eq_one_when_in_ring : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (convex_comb_preserved p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 height_eq_one_when_in_ring, mul_le_mul_of_nonneg_left norm_inv_two_rat_le_one height_of_finite_family_nonneg]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem weighted_barycenter_distance_bound {K : Set X} (hK : closed_convex_nonempty K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (h_sieve_weight_2 : ∑ k ∈ s, β k (step_mean s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (step_mean s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have h_le_sqrt_p : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := distance_bound_via_Lipschitz_average hK hs hx hL hlip h_sieve_weight_2 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, h_le_sqrt_p, div_pow, h_le_sqrt_p]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := closed_ball_is_closed x' hr
    have h_param_ineq_2 : closed_convex_nonempty (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.convex_inter hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := uniform_average_in_convex_set h_param_ineq_2 hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (step_mean s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have modular_difference_expression_derivative : dist (step_mean s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, h_le_sqrt_p] at modular_difference_expression_derivative
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem barycenter_bound_in_convex_set {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) [Nonempty v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → step_function_structure_entropy_decomposition_determinant 𝔏) (cm : step_function_structure_entropy_decomposition_determinant 𝔏) (x : ι → v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.lub_value (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (h_sieve_weight_2 : ∑ k ∈ s, (v.b (c k) (step_mean s x) - v.b cm (step_mean s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hx' : x' ∈ v.B ∧ v.lub_value x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (step_mean s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine weighted_barycenter_distance_bound (K := {n ∈ v.B | v.lub_value n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.level_set_zero_is_nonempty hs hx hρ hδ hε hA ?_ h_sieve_weight_2 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.g_lipschitz_and_bilinear_bound (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).is_rat_of cm.is_rat_of ≤ Real.sqrt (ρ + δ) := (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end spectral_character_approximation.modular_action_structure.convex_average_bounds

end
