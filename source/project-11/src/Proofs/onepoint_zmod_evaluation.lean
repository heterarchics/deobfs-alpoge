module

public import Proofs.jordan_block_gauss_sum
import Proofs.orthogonal_pair_congruence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace teichmuller_eval_continuity
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem finSum_toOnePoint_eval (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : lift_along_embedding p y (onepoint_embedding_zmodp_to_k p t) = y t :=
  congrArg y (Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective t)

theorem sum_reindexing_one_point (g : OnePoint K → ℝ) : ∑ v ∈ one_point_embedding_finset p K, g v = ∑ t, g (onepoint_embedding_zmodp_to_k p t) := Finset.sum_map ..

theorem sum_split_onepoint_zmod (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem sum_const_onepoint_zmod_teichmuller_eval_continuity_2 (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_split_onepoint_zmod, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem off_diagonal_constant_sum (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sum_split_onepoint_zmod, mul_add]

variable [Infinite K]

theorem eval_of_projective_map_sum {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, is_step_function_matrix_step_filtration_foundations (y t) R) (s : OnePoint K) :
    (evaluate_at_onepoint (one_point_embedding_finset p K) (lift_along_embedding p y) R s).step_mean = ∑ t, (y t).step_mean := by
  have approximation_step_frobenius_approximation_convergence : ∀ v, (construct_structured_object_probabilistic_independence_bounds (one_point_embedding_finset p K) (lift_along_embedding p y) R).z v = lift_along_embedding p y ((one_point_embedding_finset p K).equivFin.symm v).1 := fun v =>
    (hy _).step_function_truncate
  rw [evaluate_at_onepoint, matrix_step_function_data_structure.euclidean_sequence_length_sum _ (pair_s_one_ne_zero s)]
  simp only [approximation_step_frobenius_approximation_convergence]
  rw [(one_point_embedding_finset p K).equivFin.symm.sum_comp fun v => (lift_along_embedding p y v.1).step_mean,
    Finset.sum_coe_sort _ fun v => (lift_along_embedding p y v).step_mean, sum_reindexing_one_point]
  simp only [finSum_toOnePoint_eval]

omit [Infinite K] in
theorem eval_linear_transform_eq (b : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : pair_with_step_bound M) (s : OnePoint K) :
    (b.proj_map_x g hg c).step_mean = (b.support_pair (embed_pair_at_index s)).step_mean := by
  simp only [step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step, step_function_structure_matrix_step_filtration_foundations.proj_map_x, step_function_structure_matrix_step_filtration_foundations.support_pair, step_function_props.smul_step_commutes, finite_strict_complete_distance.val_unfold, integral_element_structure.swap_image_rank_one hg,
    integral_element_structure.pointwise_equals_global_limit _ (pair_s_one_ne_zero s)]

variable (P : integral_data p M)

theorem eval_decompose_teichmuller_eval_continuity_2 (j : OnePoint (ZMod p)) : (P.eval_fiber_at_infinity j).step_mean = P.c.z.step_mean + ∑ a, (P.z j a).step_mean :=
  (eval_of_projective_map_sum (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sum_split_onepoint_zmod _)

theorem eval_decompose_teichmuller_eval_continuity_3 (a b : ZMod p) :
    (P.eval_linear_fiber_at_infinity a b).step_mean = (P.z OnePoint.infty b).step_mean + ∑ s : ZMod p, (P.z s (a + s * b)).step_mean :=
  (eval_of_projective_map_sum (fun t => by cases t <;> exact P.int _ _) _).trans (sum_split_onepoint_zmod _)

theorem eval_H_decompose (j : OnePoint (ZMod p)) : (P.H j).step_mean = P.c.z.step_mean + ∑ a, (P.z j a).step_mean :=
  (eval_linear_transform_eq _ _ _ OnePoint.infty).trans (eval_decompose_teichmuller_eval_continuity_2 P j)

theorem eval_decompose_teichmuller_eval_continuity_4 (hH : ∀ j, is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R)) :
    P.V_sum.step_mean = P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean := by
  rw [integral_data.V_sum, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, eval_of_projective_map_sum hH, step_function_structure_entropy_decomposition_determinant.mass_smul]
  simp only [eval_H_decompose, Finset.sum_add_distrib, sum_const_onepoint_zmod_teichmuller_eval_continuity_2, NNReal.coe_natCast]
  linear_combination p * P.c.H_dominates_image.orthogonal_pair_valuation_sum_zero

theorem combined_eval_identity : ∑ j, (P.eval_fiber_at_infinity j).step_mean + ∑ a, ∑ b, (P.eval_linear_fiber_at_infinity a b).step_mean =
    (p + 1) * (P.c.z.step_mean + ∑ j, ∑ a, (P.z j a).step_mean) := by
  simp only [eval_decompose_teichmuller_eval_continuity_2, eval_decompose_teichmuller_eval_continuity_3]
  rw [off_diagonal_constant_sum fun j a => (P.z j a).step_mean, Finset.sum_add_distrib, sum_const_onepoint_zmod_teichmuller_eval_continuity_2]
  ring

end teichmuller_eval_continuity
end entropy_decomposition_determinant.probabilistic_independence_bounds
