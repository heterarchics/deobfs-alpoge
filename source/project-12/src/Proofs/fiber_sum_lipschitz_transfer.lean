module

public import Proofs.probabilistic_independence_bounds_3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem inv_fun_left_inverse_on_onepoint (v : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) (onepoint_embedding_zmodp_to_k p v) = v :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective v
theorem predicate_transfer_via_inverse_embedding {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p), P (Function.invFun (onepoint_embedding_zmodp_to_k p) w) := fun w hw => by
  obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_map.1 hw
  rw [inv_fun_left_inverse_on_onepoint]
  exact h v boolean_component_weight
theorem sum_congr_left (h : ∀ v ∈ C, z v = z' v) (s) : map_fiber_function p C z s = map_fiber_function p C z' s := congr_valuation_probabilistic_independence_bounds p _ _ _ _ (predicate_transfer_via_inverse_embedding h)
theorem sum_le_total (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, inner_product_form (z v) u ≤ inner_product_form (map_fiber_function p C z s) u := by
  simpa only [map_fiber_function, Finset.sum_map, inv_fun_left_inverse_on_onepoint] using
    sum_eval_le_agg_eval p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) u
theorem sum_empty_eq_zero (z : OnePoint (ZMod p) → M.F) (s) : map_fiber_function p ∅ z s = 0 :=
  norm_eq_zero_iff_normed_cone_structure.1 (le_antisymm (norm_agg_le_sum_norm p _ _ _) (norm_nonneg_normed_cone_structure_2 _))
theorem sum_singleton_eq_value {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : map_fiber_function p C z s = z a := by
  rw [map_fiber_function, extend_finset_zero p _ _ (N := {onepoint_embedding_zmodp_to_k p a}) (by simpa using ha), agg_singleton_eq_self, inv_fun_left_inverse_on_onepoint]
  intro w hw kernel_nonzero_3
  obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_map.1 hw
  rw [inv_fun_left_inverse_on_onepoint]
  exact h0 v boolean_component_weight fun e => kernel_nonzero_3 (by simp [e])

variable {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z v))
include hn hk
theorem sum_satisfies_relation (s) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (map_fiber_function p C z s) := distance_preserved_under_construction p _ _ _ hn (predicate_transfer_via_inverse_embedding hk)
theorem sum_add_constant (c : ℝ≥0) (s) : map_fiber_function p C (fun v => z v ⊞₂ c • n) s = map_fiber_function p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [map_fiber_function, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    shift_linearity_of_construction p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) hn (predicate_transfer_via_inverse_embedding hk) fun _ => c
theorem sum_distributes_over_pairing (s) : inner_product_form n (map_fiber_function p C z s) = ∑ v ∈ C, inner_product_form n (z v) := by
  have h₁ := sum_le_total C z s n
  have h₂ := sum_le_total C z s n'
  have h₃ := (hn.step_decomposition_iff _).1 (sum_satisfies_relation hn hk s)
  have h₄ : ∑ v ∈ C, inner_product_form (z v) n + ∑ v ∈ C, inner_product_form (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v boolean_component_weight => (hn.step_decomposition_iff _).1 (hk v boolean_component_weight)
  simp only [dist_symm_normed_cone_structure n]
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
