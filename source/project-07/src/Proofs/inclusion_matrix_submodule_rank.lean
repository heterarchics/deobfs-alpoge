module

public import Proofs.matrix_submodule_lattice

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace concentration_distance_and_product_bounds
open adelic_structure
variable {A : adelic_structure} {ι κ κ' μ : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]

theorem sum_inl_reindex (x : ι ⊕ κ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [mulVec_apply_x, left_inclusion_matrix]

omit [Fintype ι] in
theorem sum_inr_reindex (z : κ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [mulVec_apply_x, right_inclusion_matrix]

theorem right_inclusion_transpose_mul_self [DecidableEq κ] : (right_inclusion_matrix ι κ).transpose * right_inclusion_matrix ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, right_inclusion_matrix, Matrix.one_apply, eq_comm]

theorem sub_module_map_eq_bot_flat (S : A.M.Sub (ι ⊕ κ)) : psi_bot_comap (left_inclusion_matrix ι κ) S = mapped_sub (right_inclusion_matrix ι κ) (flat S) := by
  refine sub_ext_of_mem_iff fun x => ?_
  simp only [mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, mem_sub_map, sum_inl_reindex, sum_inr_reindex]
  constructor
  · rintro ⟨hx, h0⟩
    have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩

theorem right_inclusion_map_injective {T T' : A.M.Sub κ} (h : mapped_sub (right_inclusion_matrix ι κ) T = mapped_sub (right_inclusion_matrix ι κ) T') : T = T' := by
  classical
  have := congrArg (mapped_sub (right_inclusion_matrix ι κ).transpose) h
  rwa [pullback_compose, pullback_compose, right_inclusion_transpose_mul_self, mapped_sub, mapped_sub, rank_one_eq_one, sub_map_one, sub_map_one] at this

theorem rank_additivity_decomposition_matrix_rank_submodule_2 (S : A.M.Sub (ι ⊕ κ)) : finite_strict_complete_distance.log_cubed_bound S = finite_strict_complete_distance.log_cubed_bound (invariant_2 S) + finite_strict_complete_distance.log_cubed_bound (flat S) := by
  classical
  have hs : matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ).transpose * matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ) = 1 := by
    rw [← int_to_ring_map_mul, right_inclusion_transpose_mul_self, rank_one_eq_one]
  rw [finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) S, ← rank_eq_of_map_split hs (flat S)]
  exact congrArg (_ + finite_strict_complete_distance.log_cubed_bound ·) (sub_module_map_eq_bot_flat S)

theorem matrix_product_submodule_commute (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    psi_bot_comap s (mapped_sub t S) = mapped_sub t (psi_bot_comap (s * t) S) := by
  refine sub_ext_of_mem_iff fun z => ?_
  simp only [mem_submodule_inf_iff, mem_sub_comap, mem_submodule_bot_iff, mem_sub_map, int_to_ring_map_mul, mulVec_mul_assoc]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩

section section_start_14
variable {p : Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q : Matrix κ' κ ℤ}
  (h₁ : left_inclusion_matrix ι κ' * p = left_inclusion_matrix ι κ) (h₂ : p * right_inclusion_matrix ι κ = right_inclusion_matrix ι κ' * q) (S : A.M.Sub (ι ⊕ κ))
include h₁

theorem projection_preserves_matrix_rank_submodule : invariant_2 (mapped_sub p S) = invariant_2 S := by
  rw [invariant_2, ← mapped_sub, pullback_compose, h₁]

include h₂

theorem flat_map_commutation : flat (mapped_sub p S) = mapped_sub q (flat S) := by
  apply right_inclusion_map_injective (ι := ι)
  rw [← sub_module_map_eq_bot_flat, matrix_product_submodule_commute, h₁, sub_module_map_eq_bot_flat, pullback_compose, pullback_compose, h₂]

theorem rank_difference_invariance :
    finite_strict_complete_distance.log_cubed_bound S - finite_strict_complete_distance.log_cubed_bound (mapped_sub p S) = finite_strict_complete_distance.log_cubed_bound (flat S) - finite_strict_complete_distance.log_cubed_bound (mapped_sub q (flat S)) := by
  rw [rank_additivity_decomposition_matrix_rank_submodule_2 S, rank_additivity_decomposition_matrix_rank_submodule_2 (mapped_sub p S), projection_preserves_matrix_rank_submodule h₁, flat_map_commutation h₁ h₂]
  ring

theorem prime_level_inequality (ℓ : Nat.Primes) :
    A.prime_local_relation_measure ℓ (left_inclusion_matrix ι κ) S + A.prime_local_relation_measure ℓ q (flat S) ≤ A.prime_local_relation_measure ℓ (left_inclusion_matrix ι κ') (mapped_sub p S) + A.prime_local_relation_measure ℓ p S := by
  classical
  rw [← valuation_subadditivity_submodule_elimination_and_entropy, h₁, sub_module_map_eq_bot_flat, sub_module_map_eq_bot_flat, flat_map_commutation h₁ h₂, lattice_map_of_inverse ℓ right_inclusion_transpose_mul_self,
    lattice_map_of_inverse ℓ right_inclusion_transpose_mul_self, sub_map_map, h₂, ← sub_map_map]
  exact add_le_add_right (rel_map_le_map_of_splitting _ right_inclusion_transpose_mul_self _ _) _

theorem global_inequality :
    A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + A.total_log_prime_weighted_measure q (flat S) ≤ A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ') (mapped_sub p S) + A.total_log_prime_weighted_measure p S :=
  log_weighted_sum_ineq (prime_level_inequality h₁ h₂ S)

end section_start_14

def option_sum_equiv_matrix_rank_submodule (ι : Type) {κ κ' : Type} (e : Option κ' ≃ κ) : Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp

omit [Fintype κ] in
theorem inclusion_matrix_factorization (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    left_inclusion_matrix ι κ' * option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v) = left_inclusion_matrix ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, left_inclusion_matrix, option_elim_matrix, option_sum_equiv_matrix_rank_submodule, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, left_inclusion_matrix, option_elim_matrix, option_sum_equiv_matrix_rank_submodule]

theorem matrix_product_identity_matrix_rank_submodule (e : Option κ' ≃ κ) (v : κ' → ℤ) :
    option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v) * right_inclusion_matrix ι κ = right_inclusion_matrix ι κ' * option_elim_matrix e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, right_inclusion_matrix, option_elim_matrix, option_sum_equiv_matrix_rank_submodule]

theorem Box_extend {T : A.M.Sub κ} {a' : κ → ℝ} {c' : κ → ℕ} {X' y'} (h' : A.sub_elimination_relation κ T a' c' X' y')
    {a : ι → ℝ} {c : ι → ℕ} {X y} (S : A.M.Sub (ι ⊕ κ)) (hT : T = flat S) (h : A.sub_elimination_relation ι (invariant_2 S) a c X y) :
    ∃ X'', X' + A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + X ≤ X'' ∧
      A.sub_elimination_relation (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht : left_inclusion_matrix ι κ = equivalence_permutation_matrix ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi : i' = i <;> simp [left_inclusion_matrix, equivalence_permutation_matrix, hi]
      · exact isEmptyElim k
    obtain ⟨h0, h_defect_zero⟩ := equiv_reindex_defect_zero (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert h_defect_zero using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' boolean_component_weight _ ih =>
    subst hT
    have h₁ := inclusion_matrix_factorization (ι := ι) e v
    have h₂ := matrix_product_identity_matrix_rank_submodule (ι := ι) e v
    obtain ⟨X₁, hX, h_defect_zero⟩ := ih (mapped_sub (option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v)) S) (flat_map_commutation h₁ h₂ S).symm
      (by rwa [projection_preserves_matrix_rank_submodule h₁])
    have reduce_polynomial_identity_to_S := sub_elimination_relation.step (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y + y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact boolean_component_weight k hj)
      (by convert h_defect_zero using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.total_log_prime_weighted_measure (option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v)) S + X₁, ?_, ?_⟩
    · calc A.total_log_prime_weighted_measure (option_elim_matrix e v) (flat S) + X' + A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + X
          = A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) S + A.total_log_prime_weighted_measure (option_elim_matrix e v) (flat S) + (X' + X) := by ring
        _ ≤ _ := add_le_add_left (global_inequality h₁ h₂ S) _
        _ = A.total_log_prime_weighted_measure (option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v)) S +
            (X' + A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ') (mapped_sub (option_elim_matrix (option_sum_equiv_matrix_rank_submodule ι e) (Sum.elim 0 v)) S) + X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [rank_difference_invariance h₁ h₂] at reduce_polynomial_identity_to_S
      convert reduce_polynomial_identity_to_S using 1
      simp only [option_sum_equiv_matrix_rank_submodule, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring

end concentration_distance_and_product_bounds
end entropy_decomposition_determinant
