module

public import Proofs.submodule_dimension_delta
public import Proofs.incidence_matrix_rank
public import Proofs.taylor_factor_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

namespace rank_submodule_and_taylor_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem field_value_nonzero (F : labeled_edge_structure A k) (v : Fin k) : F.eval_polynomial_at_node v ≠ 0 := by
  unfold labeled_edge_structure.eval_polynomial_at_node labeled_edge_structure.node_polynomial_product_step_function_and_node_energy
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem mulVec_injective_rank_submodule_and_taylor_bounds (F : labeled_edge_structure A k) : Function.Injective F.interpolation_matrix.mulVec := by
  intro x y hxy
  funext lift_vec_to_O
  obtain ⟨Q, hQ⟩ := matrix_factorization_exists_rank_submodule_and_taylor_bounds F lift_vec_to_O.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.eval_polynomial_at_node lift_vec_to_O.2 ^ (2 * (2 * F.pair_relation_def)) ≠ 0 := pow_ne_zero _ (field_value_nonzero F lift_vec_to_O.2)
  have h2 := congrFun (smul_right_injective _ hc h) lift_vec_to_O.1
  simpa [Matrix.mulVec, dotProduct, ite_choice] using h2

theorem sub_module_dim_monotone {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : finite_strict_complete_distance.is_pow_of_succ U ≤ finite_strict_complete_distance.is_pow_of_succ U' := by
  unfold finite_strict_complete_distance.is_pow_of_succ
  refine ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite _ _) ?_
  have h1 := distance_structure_entropy_decomposition_determinant.rel_meet_contract _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.rel_inf_eq_rel] at h1

end rank_submodule_and_taylor_bounds

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem single_coordinate_change_bound (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.pair_relation_def))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T) ≤ A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T') +
      ENNReal.ofReal (F.p_adic_weight_step_function_and_node_energy ℓ v * (finite_strict_complete_distance.is_pow_of_succ (T v) - finite_strict_complete_distance.is_pow_of_succ (T' v))) := by
  obtain ⟨Q, hQ⟩ := rank_submodule_and_taylor_bounds.matrix_factorization_exists_rank_submodule_and_taylor_bounds F v
  have hd := rank_submodule_and_taylor_bounds.field_value_nonzero F v
  have h := rank_submodule_and_taylor_bounds.matroid_rank_change_bound ℓ F.interpolation_matrix Q (pow_ne_zero (2 * (2 * F.pair_relation_def)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.eval_polynomial_at_node v ^ (2 * (2 * F.pair_relation_def))) : ℝ) = F.p_adic_weight_step_function_and_node_energy ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.eval_polynomial_at_node v ^ (2 * (2 * F.pair_relation_def))) = 2 * (2 * F.pair_relation_def) * padicValInt ℓ (F.eval_polynomial_at_node v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold labeled_edge_structure.p_adic_weight_step_function_and_node_energy
    push_cast
    ring
  rwa [he] at h

theorem antitone_chain_measure_bound (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * F.pair_relation_def)
    {B : ℕ → integral_element_structure A.M} (hB : Antitone B) (hfin : ∀ i, (B i).bdd_above_condition) :
    A.prime_local_relation_measure ℓ F.interpolation_matrix (F.product_submodule_step_function_and_node_energy b B) ≤
      A.prime_local_relation_measure ℓ F.interpolation_matrix F.S + ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.pair_relation_def)) := fun s w =>
    if w ∈ s then F.submodule_for_index b B w ⊓ reverse_window_sequence (F.E.z w) F.pair_relation_def else F.submodule_for_index b B w
  have he0 : ∀ v, 0 ≤ F.p_adic_weight_step_function_and_node_energy ℓ v := fun v => by
    unfold labeled_edge_structure.p_adic_weight_step_function_and_node_energy
    positivity
  have moller_character_formula : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (rank_submodule_and_taylor_bounds.sub_module_dim_monotone inf_le_left)
  have reduce_polynomial_identity_to_S : ∀ s : Finset (Fin k), A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U ∅)) ≤
      A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U s)) + ENNReal.ofReal (∑ v ∈ s, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : finite_strict_complete_distance.is_pow_of_succ (U s a) - finite_strict_complete_distance.is_pow_of_succ (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.single_coordinate_change_bound ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U ∅))
          ≤ A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U s)) + ENNReal.ofReal (∑ v ∈ s, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) := ih
        _ ≤ A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U (insert a s))) + ENNReal.ofReal (F.p_adic_weight_step_function_and_node_energy ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (moller_character_formula a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (moller_character_formula v)), Finset.sum_insert ha]
  have h0 : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U ∅) = F.product_submodule_step_function_and_node_energy b B := by
    unfold labeled_edge_structure.product_submodule_step_function_and_node_energy
    congr 1
  have hS : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U Finset.univ) ≤ F.S := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_monotone fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U ∅))
      ≤ A.prime_local_relation_measure ℓ F.interpolation_matrix (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) := reduce_polynomial_identity_to_S Finset.univ
    _ ≤ A.prime_local_relation_measure ℓ F.interpolation_matrix F.S + ENNReal.ofReal (∑ v, F.p_adic_weight_step_function_and_node_energy ℓ v * F.delta b B v) :=
        add_le_add (monotone_in_subsets ℓ (rank_submodule_and_taylor_bounds.mulVec_injective_rank_submodule_and_taylor_bounds F) hS) le_rfl

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights
