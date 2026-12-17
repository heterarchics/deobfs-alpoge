module
public import Proofs.height_decomposition_norm
import Proofs.projective_line_sum_identities

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace teichmuller_eval_continuity
open normed_smul_metric_space matrix_step_filtration_foundations Classical
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

abbrev projective_three_points (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section term_onunwc
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem moller_invariance_under_gl2 (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p N w s) = norm_from_origin (limit_of_frobenius_twists p N z s) := by
  have boolean_component_weight : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v boolean_component_weight
    rw [← hN] at boolean_component_weight
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 boolean_component_weight
    rw [inv_smul_smul, h u hu]
  have e := sum_gl_invariant p N z s γ
  rw [hN] at e
  rw [norm_independent_of_basepoint_probabilistic_independence_bounds_3 p N w s (γ • s), sum_congr_probabilistic_independence_bounds p N w _ _ boolean_component_weight, e]

variable {z w : OnePoint K → M.F}

theorem moller_swap_zero_one (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) w s) = norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine moller_invariance_under_gl2 γ ?_ ?_ s
  · simp only [projective_three_points, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v boolean_component_weight
    simp only [projective_three_points, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
    rcases boolean_component_weight with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem moller_swap_zero_inf_one (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) w s) = norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine moller_invariance_under_gl2 γ ?_ ?_ s
  · ext v
    simp only [projective_three_points, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v boolean_component_weight
    simp only [projective_three_points, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
    rcases boolean_component_weight with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end term_onunwc

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem embedding_zmod2_preserves_points : onepoint_embedding_zmodp_to_k 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    onepoint_embedding_zmodp_to_k 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ onepoint_embedding_zmodp_to_k (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [onepoint_embedding_zmodp_to_k]

omit [Infinite K] in
theorem eq_teichmuller_eval_continuity : one_point_embedding_finset 2 K = projective_three_points K := by
  obtain ⟨e0, e1, block_index_injection⟩ := embedding_zmod2_preserves_points (K := K)
  ext v
  simp only [one_point_embedding_finset, projective_three_points, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr block_index_injection)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, block_index_injection⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem interpolation_agreement_on_three_points {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_along_embedding 2 y) s = limit_of_frobenius_twists 2 (projective_three_points K) w s := by
  obtain ⟨e0, e1, block_index_injection⟩ := embedding_zmod2_preserves_points (K := K)
  rw [eq_teichmuller_eval_continuity]
  refine sum_congr_probabilistic_independence_bounds 2 _ _ _ s fun v boolean_component_weight => ?_
  simp only [projective_three_points, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight
  rcases boolean_component_weight with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, embedding_eval_at_s], by rw [h₁, ← e1, embedding_eval_at_s], by rw [h, ← block_index_injection, embedding_eval_at_s]]

theorem interpolation_sum_decomposition (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_fiber_function 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, block_index_injection⟩ := embedding_zmod2_preserves_points (K := K)
  have approximation_step_frobenius_approximation_convergence (t : OnePoint (ZMod 2)) : lift_fiber_function (K := K) 0 z j (onepoint_embedding_zmodp_to_k 2 t) = t.elim 0 (z j) := embedding_eval_at_s _ t
  have height_zero_one_bound_2 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [eq_teichmuller_eval_continuity, sum_subset_zero_ext 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), sum_pair_2 2 _ s height_zero_one_bound_2,
    ← e0, ← e1, approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence]
  · rfl
  · intro v
    simp only [projective_three_points, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v boolean_component_weight hv'
    simp only [projective_three_points, Finset.mem_insert, Finset.mem_singleton] at boolean_component_weight hv'
    obtain rfl : v = ∞ := by tauto
    rw [← block_index_injection, approximation_step_frobenius_approximation_convergence]
    rfl

theorem ternary_operator_quadratic_inequality (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = limit_of_frobenius_twists 2 (projective_three_points K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, norm_from_origin (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, norm_from_origin (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, norm_from_origin (z j a) ^ 2 ≤
      norm_from_origin (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_along_embedding 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, interpolation_agreement_on_three_points h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : pair_with_step_bound M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, op_zero_right 0, is_step_function_matrix_step_filtration_foundations.zero_2⟩, rfl, rfl⟩
  have hp := span_abbrev 0 c z ∞
  simp only [hc, hc', normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3] at hp
  have star (j : OnePoint (ZMod 2)) : (complex_place_gaussian_factor 2 (one_point_embedding_finset 2 K) (lift_fiber_function 0 z j)).proj_map_x 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [martingale_type_via_monotone_linear_growth.zero_chain_eq (hz := hc), limit_component_identity, interpolation_sum_decomposition]
  simp only [star, circumcenter_eq_via_one_point _ _ _ ∞, interpolation_sum_decomposition, op_zero_right, norm_zero_normed_cone_structure_3] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : norm_from_origin (limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_linear_fiber_function z a b) ∞) =
      norm_from_origin (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [lift_linear_fiber_function, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end teichmuller_eval_continuity
end entropy_decomposition_determinant.probabilistic_independence_bounds
