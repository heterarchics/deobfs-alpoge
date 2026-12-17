module

public import Proofs.degree_norm_inequality
import Proofs.onepoint_zmod_evaluation

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace teichmuller_eval_continuity
open normed_smul_metric_space matrix_step_filtration_foundations Classical
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

abbrev projective_three_points (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section term_faibgo
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem gl_action_sum_invariance (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p N w s) = norm_from_origin (limit_of_frobenius_twists p N z s) := by
  rw [← agg_gl_invariant p N z s γ, norm_independent_of_basepoint_probabilistic_independence_bounds_2 p N w s (γ • s), hN]
  refine congrArg norm_from_origin (congr_valuation_probabilistic_independence_bounds p N _ _ _ fun v boolean_component_weight => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ boolean_component_weight)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem swap_zero_one_equality (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) w s) = norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine gl_action_sum_invariance γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem cyclic_permutation_equality (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) w s) = norm_from_origin (limit_of_frobenius_twists p (projective_three_points K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine gl_action_sum_invariance γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end term_faibgo

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem embedding_preserves_three_points : onepoint_embedding_zmodp_to_k 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    onepoint_embedding_zmodp_to_k 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ onepoint_embedding_zmodp_to_k (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem embedded_set_equals_three_points : one_point_embedding_finset 2 K = projective_three_points K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [one_point_embedding_finset, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, embedding_preserves_three_points.1, embedding_preserves_three_points.2.1, embedding_preserves_three_points.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem lifted_sum_equals_direct_sum {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_along_embedding 2 y) s = limit_of_frobenius_twists 2 (projective_three_points K) w s := by
  rw [embedded_set_equals_three_points]
  refine congr_valuation_probabilistic_independence_bounds 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨embedding_preserves_three_points (K := K).1 ▸ finSum_toOnePoint_eval y _, embedding_preserves_three_points (K := K).2.1 ▸ finSum_toOnePoint_eval y _, finSum_toOnePoint_eval y ∞⟩

theorem eval_at_infinity_gives_binary_op (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_fiber_function 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [lift_fiber_function, lifted_sum_equals_direct_sum (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    extend_finset_zero 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), agg_pair_eq_binary_op 2 _ s ne]
  simp

theorem main_sum_of_squares_inequality (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = limit_of_frobenius_twists 2 (projective_three_points K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, norm_from_origin (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, norm_from_origin (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, norm_from_origin (z j a) ^ 2 ≤
      norm_from_origin (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      limit_of_frobenius_twists 2 (one_point_embedding_finset 2 K) (lift_along_embedding 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, lifted_sum_equals_direct_sum h₀ h₁ h]
  let c : pair_with_step_bound M := ⟨0, 0, 0, infop_zero_right 0, is_step_function_matrix_step_filtration_foundations.zero_2⟩
  have count := half_module (p := 2) 0 c z ∞
  simp only [c, normed_smul_metric_space.norm_smul_zero, infop_zero_right, norm_zero_normed_cone_structure_2, transcendental_extension_transcendental_valuation_approximation_2.proj_map_trivial_when_z_zero _ _ _ c rfl, eval_at_point_probabilistic_independence_bounds, invariant_under_point 2 _ _ ∞, eval_at_infinity_gives_binary_op,
    lift_linear_fiber_function, three] at count
  simpa using count
end Two

end teichmuller_eval_continuity
end entropy_decomposition_determinant.probabilistic_independence_bounds
