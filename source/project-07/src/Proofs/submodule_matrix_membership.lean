module

public import Proofs.matrix_prime_defect

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
namespace submodule_equiv_and_matrix
variable {A : adelic_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext_of_mem_iff {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem mulVec_apply_x (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : base_tag_true A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_sub_map (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_2.Sub.map t S).1 ↔ ∃ y ∈ S.1, base_tag_true A.M.W t y = x := Submodule.mem_map

theorem mem_sub_comap (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t S).1 ↔ base_tag_true A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem mem_sup_sum_iff (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (sub_equiv_congr S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_sub_iSup {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem mem_submodule_bot_iff (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_submodule_inf_iff (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem equiv_matrix_vec_mul (e : ι ≃ κ) (x : ι → A.M.W) : base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [mulVec_apply_x, Finset.sum_eq_single (e.symm k)]
  · simp [equivalence_permutation_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [equivalence_permutation_matrix, this]
  · simp

theorem sum_inl_reindex (x : ι ⊕ κ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [mulVec_apply_x, left_inclusion_matrix, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem sum_inr_reindex (x : κ → A.M.W) : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [mulVec_apply_x, right_inclusion_matrix, apply_ite (Int.cast (R := ℚ))]

theorem mem_equiv_iff (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (bounded_equiv e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [mem_sub_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [equiv_matrix_vec_mul] using hy
  · intro h
    exact ⟨_, h, by simp [equiv_matrix_vec_mul]⟩

theorem mem_of_sum_iff (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (invariant_2 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [mem_sub_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [sum_inl_reindex]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [sum_inl_reindex]⟩

theorem sub_mem_sum_inr (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [mem_sub_comap, sum_inr_reindex]

open Classical in
theorem single_index_eval (j : ι) (x : ι → A.M.W) :
    base_tag_true A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem diag_inf_eq_finset_inf (U : ι → A.M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf U = bounded_equiv (Equiv.uniqueProd ι Unit) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [mem_equiv_iff, mem_sub_iSup]
    intro j
    have := (mem_sub_comap _ _ _).1 ((iInf_le _ j : matrix_step_filtration_foundations.singletons_iInf U ≤ _) hx)
    rwa [single_index_eval] at this
  · rw [mem_equiv_iff, mem_sub_iSup] at hx
    refine (mem_sub_comap _ _ _).2 ?_
    rw [single_index_eval]
    exact hx j

theorem pi_sub_mem_iff (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [diag_inf_eq_finset_inf, mem_equiv_iff, mem_sub_iSup]
  rfl

end submodule_equiv_and_matrix
end adelic_structure
end entropy_decomposition_determinant
