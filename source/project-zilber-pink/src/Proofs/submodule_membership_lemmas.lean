module
public import Proofs.matrix_prime_defect

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
namespace submodule_equiv_and_matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem submodule_extensionality {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := matroid_structure_entropy_decomposition_determinant_4.Sub.ext h

omit [Fintype κ] in
theorem mulVec_apply_x (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : multiplicative_action_instance A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_map_iff_exists (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.map t S).1 ↔ ∃ y ∈ S.1, multiplicative_action_instance A.M.W t y = x := Iff.rfl

theorem mem_preimage_iff_x (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t S).1 ↔ multiplicative_action_instance A.M.W t x ∈ S.1 := Iff.rfl

theorem mem_sup_sum_iff (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (finsum_is_O_of_each_is_O S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_sub_iSup {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup

theorem mem_bot_iff_x (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem submodule_inf_membership (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem equiv_reindex_apply (e : ι ≃ κ) (x : ι → A.M.W) : multiplicative_action_instance A.M.W (equivalence_permutation_matrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [mulVec_apply_x, Finset.sum_eq_single (e.symm k)]
  · simp [equivalence_permutation_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [equivalence_permutation_matrix, this]
  · simp

theorem sum_inl_reindex_eq_inl_comp (x : ι ⊕ κ → A.M.W) : multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [mulVec_apply_x, matrix_map_int_to_ring, left_inclusion_matrix]

omit [Fintype ι] in
theorem sum_elim_zero (x : κ → A.M.W) : multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix]
  | inr k =>
    rw [mulVec_apply_x, Finset.sum_eq_single k]
    · simp [matrix_map_int_to_ring, right_inclusion_matrix]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [matrix_map_int_to_ring, right_inclusion_matrix, this]
    · simp

theorem mem_reindex_iff_comp (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (perm_2 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, multiplicative_action_instance A.M.W (equivalence_permutation_matrix ℚ e) y = x) ↔ _
  simp only [equiv_reindex_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem sub_sum_inl_mem_iff (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (submodule_map_sum_elim_zero S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) y = x) ↔ _
  simp only [sum_inl_reindex_eq_inl_comp]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem mem_comap_sum_map_iff (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change multiplicative_action_instance A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x ∈ S.1 ↔ _
  rw [sum_elim_zero]

open Classical in
theorem single_apply_eq (j : ι) (x : ι → A.M.W) :
    multiplicative_action_instance A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem diag_inf_eq_finset_inf (U : ι → A.M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf U = perm_2 (Equiv.uniqueProd ι Unit) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U) := by
  refine le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_) ?_
  · rw [mem_reindex_iff_comp, mem_sub_iSup]
    intro j
    have hle : matrix_step_filtration_foundations.singletons_iInf U ≤ _ := iInf_le _ j
    have hj := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hle hx
    change multiplicative_action_instance A.M.W _ x ∈ (U j).1 at hj
    rw [single_apply_eq] at hj
    simpa using hj
  · unfold matrix_step_filtration_foundations.singletons_iInf
    refine le_iInf fun j => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_
    change multiplicative_action_instance A.M.W _ x ∈ (U j).1
    rw [single_apply_eq]
    rw [mem_reindex_iff_comp, mem_sub_iSup] at hx
    simpa using hx j

theorem pi_mem_iff_forall (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [diag_inf_eq_finset_inf, mem_reindex_iff_comp, mem_sub_iSup]
  simp

end submodule_equiv_and_matrix
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
