import Proofs.fiber_degree_bound_chain

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.algebraic_number_theory_minkowski

private theorem cons_cons_eval_eq_add {p : ℕ} [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    mackey_prime_characteristic p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have height_zero_one_bound : N 0 ≠ N 1 := hN.ne (by simp)
  unfold mackey_prime_characteristic
  refine (probabilistic_independence_bounds.extend_finset_zero p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (probabilistic_independence_bounds.agg_pair_eq_binary_op p _ s height_zero_one_bound).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem eval_lipschitz_bound_fiber_degree_bound_chain {p : ℕ} [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (mackey_prime_characteristic p N z s) (mackey_prime_characteristic p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold mackey_prime_characteristic
  refine (probabilistic_independence_bounds.dist_agg_le_sum_dist p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem distance_sum_bound_fiber_degree_bound_chain_3 : distance_sum_bound_fiber_degree_bound_chain_2 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_lift_preserves_pair := cons_cons_eval_eq_add W hK (u 0) (u 1) (constant_term_to_one_point s)
  calc dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (u 0 ⊞₂ u 1)
      = dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s))
          (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u' (constant_term_to_one_point s)) := by rw [h_lift_preserves_pair]
    _ ≤ ∑ v, dist (u v) (u' v) := eval_lipschitz_bound_fiber_degree_bound_chain W hK u u' _
    _ = ∑ v : Fin k, normed_smul_metric_space.hermitian_norm (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', normed_smul_metric_space.hermitian_norm]

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
