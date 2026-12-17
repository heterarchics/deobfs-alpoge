module
public import Proofs.probabilistic_independence
public import Proofs.signed_support_pairing_inverse

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem sum_congr_fun (h : ∀ v ∈ C, z v = z' v) : fibonacci_map_zmod_p p C z s = fibonacci_map_zmod_p p C z' s :=
  sum_congr_probabilistic_independence_bounds p _ _ _ _ (Finset.forall_mem_map.2 fun v boolean_component_weight => by simp only [inv_fun_left_id_one_point, h v boolean_component_weight])
theorem weighted_sum_le_avg (u : M.F) : ∑ v ∈ C, inner_product_form u (z v) ≤ inner_product_form u (fibonacci_map_zmod_p p C z s) := by
  simpa [inner_symm_normed_cone_structure u, inv_fun_left_id_one_point, fibonacci_map_zmod_p] using
    sum_seminorm_le_seminorm_sum p (C.map (onepoint_embedding_zmodp_to_k p)) (fun w => z (Function.invFun (onepoint_embedding_zmodp_to_k p) w)) (onepoint_embedding_zmodp_to_k p s) u
private theorem sum_shift_by_nilpotent {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ C, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (fibonacci_map_zmod_p p C z s) ∧
      fibonacci_map_zmod_p p C (fun v => z v ⊞₂ b v • n) s = fibonacci_map_zmod_p p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (onepoint_embedding_zmodp_to_k p), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w)) :=
    Finset.forall_mem_map.2 fun v boolean_component_weight => by rw [inv_fun_left_id_one_point]; exact hn.witness_equivalence_under_condition.2 (hk v boolean_component_weight)
  have e := sum_add_smul_eq p _ _ (onepoint_embedding_zmodp_to_k p s) hn hk' fun w => b (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) w)
  simp only [Finset.sum_map, inv_fun_left_id_one_point] at e
  exact ⟨hn.witness_equivalence_under_condition.1 (closeness_preserved_under_frobenius_sum p _ _ _ hn hk'), e⟩
open Classical in
theorem weighted_sum_add_scalar {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (fibonacci_map_zmod_p p C z s) ∧
      ∀ a ∈ C, fibonacci_map_zmod_p p C (fun v => if v = a then z v ⊞₂ n else z v) s = fibonacci_map_zmod_p p C z s ⊞₂ n := by
  refine ⟨(sum_shift_by_nilpotent hn hk 0).1, fun a ha => ?_⟩
  have e := (sum_shift_by_nilpotent (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact sum_congr_fun fun v _ => by split_ifs <;> simp [op_zero_right]
theorem sum_shift_by_convex_combo {P : Set M.F} (hP : convex_cone_with_addition P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, fiber_data_structure P (x v) (φ v))
    {y : M.F} (hy : fiber_data_structure P y fun u => ∑ v ∈ C, φ v u) :
    fibonacci_map_zmod_p p C (fun v => z v ⊞₂ x v) s = fibonacci_map_zmod_p p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, fiber_data_structure P w (fun u => ∑ v ∈ T, φ v u) ∧
      fibonacci_map_zmod_p p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = fibonacci_map_zmod_p p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (fiber_data_structure.zero_2 hP).congr fun u _ => by simp, by simp [op_zero_right]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨h_approximant, o, k⟩ := (hx a).cone_image_coverage
      have st := (weighted_sum_add_scalar (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v boolean_component_weight => k _ (by split_ifs; exacts [hP.box _ (hz v boolean_component_weight) _ (hx v).mem, hz v boolean_component_weight])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, valid_params_probabilistic_independence_bounds.associativity_x o (weighted_sum_add_scalar o fun v boolean_component_weight => k _ (hz v boolean_component_weight)).1 (k _ hw.mem), ← sum_congr_fun] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← fiber_data_structure.unique_2 hw hy fun _ _ => rfl, ← e]; exact sum_congr_fun fun v boolean_component_weight => by rw [ite_eq_left boolean_component_weight]
end entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
