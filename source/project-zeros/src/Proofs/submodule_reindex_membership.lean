module
public import Proofs.matrix_prime_defect

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
namespace submodule_reindex_membership
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem submodule_extensionality {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := matroid_structure_entropy_decomposition_determinant_4.Sub.ext h

omit [Fintype κ] in
theorem equiv_reindex_apply (e : ι ≃ κ) (x : ι → A.M.W) : entropy_decomposition_determinant.base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [mulVec_apply_x, equivalence_permutation_matrix, ← Equiv.eq_symm_apply]

theorem sum_inl_reindex_eq_inl_comp (x : ι ⊕ κ → A.M.W) : entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [mulVec_apply_x, matrix_map_int_to_ring, left_inclusion_matrix]

omit [Fintype ι] in
theorem sum_elim_inl_zero (x : κ → A.M.W) : entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [mulVec_apply_x, matrix_map_int_to_ring, right_inclusion_matrix]

theorem mem_bot_iff_x {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_sup_sum_iff {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (add_bounded_sub_properties S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_reindex_iff_comp {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (equiv_index e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [equiv_reindex_apply]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [equiv_reindex_apply, Function.comp_def] using hy

theorem mem_comap_sum_map_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, sum_elim_inl_zero]

theorem sub_sum_inl_mem_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (submodule_map_sum_elim_zero S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [sum_inl_reindex_eq_inl_comp (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, sum_inl_reindex_eq_inl_comp (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem mem_iinf_iff {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.tomatroid_structure_entropy_decomposition_determinant_4.iInf_in_D fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem pi_mem_iff_forall {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [matrix_step_filtration_foundations.singletons_iInf, mem_iinf_iff]; refine forall_congr' fun j => ?_
  change entropy_decomposition_determinant.base_tag_true A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [base_tag_true]

theorem mem_smul_fin_iff {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (nsmul_2 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem map_equiv_refl : equiv_index (Equiv.refl ι) S = S := submodule_extensionality fun x => by rw [mem_reindex_iff_comp]; rfl

theorem comap_comp_2 (e : ι ≃ κ) (f : κ ≃ μ) : equiv_index (e.trans f) S = equiv_index f (equiv_index e S) := submodule_extensionality fun x => by rw [mem_reindex_iff_comp, mem_reindex_iff_comp, mem_reindex_iff_comp]; rfl

theorem map_equiv_symm_inv {e : ι ≃ κ} (h : equiv_index e S = T) : equiv_index e.symm T = S := by
  subst h
  exact submodule_extensionality fun x => by
    rw [mem_reindex_iff_comp, mem_reindex_iff_comp, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem comap_sum_congr {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    equiv_index (e.sumCongr f) (add_bounded_sub_properties S T) = add_bounded_sub_properties (equiv_index e S) (equiv_index f T) := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, mem_reindex_iff_comp, mem_reindex_iff_comp]
  rfl

theorem map_equiv_sum_comm : equiv_index (Equiv.sumComm ι κ) (add_bounded_sub_properties S T) = add_bounded_sub_properties T S := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff]
  exact and_comm

theorem map_equiv_sum_assoc : equiv_index (Equiv.sumAssoc ι κ μ) (add_bounded_sub_properties (add_bounded_sub_properties S T) V) = add_bounded_sub_properties S (add_bounded_sub_properties T V) := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff, and_assoc]
  rfl

def sum_rotate_equiv (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem map_equiv_sum_rotate : equiv_index (sum_rotate_equiv ι κ μ) (add_bounded_sub_properties S (add_bounded_sub_properties T V)) = add_bounded_sub_properties T (add_bounded_sub_properties S V) := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff]
  exact and_left_comm

theorem map_equiv_sum_empty [IsEmpty κ] : equiv_index (Equiv.sumEmpty ι κ) (add_bounded_sub_properties S T) = S := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, mem_sup_sum_iff]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem sub_eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := submodule_extensionality fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem pi_sum_elim_submodule_reindex_membership (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf (Sum.elim U U') = add_bounded_sub_properties (matrix_step_filtration_foundations.singletons_iInf U) (matrix_step_filtration_foundations.singletons_iInf U') := submodule_extensionality fun x => by
  rw [pi_mem_iff_forall, mem_sup_sum_iff, pi_mem_iff_forall, pi_mem_iff_forall, Sum.forall]
  rfl

theorem map_equiv_pi (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : equiv_index e (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf (U ∘ e.symm) := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, pi_mem_iff_forall, pi_mem_iff_forall]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem pi_unit_id (U : A.M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf (fun _ : Unit => U) = U := submodule_extensionality fun x => by
  rw [pi_mem_iff_forall]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem pi_bot_x : matrix_step_filtration_foundations.singletons_iInf (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := submodule_extensionality fun x => by
  rw [pi_mem_iff_forall, mem_bot_iff_x]
  exact ⟨fun h => funext fun i => congrFun (mem_bot_iff_x.1 (h i)) (), by rintro rfl j; exact mem_bot_iff_x.2 rfl⟩

def sum_elim_equiv_sigma_fin_succ (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem equiv_succ_step (n : ℕ) : equiv_index (sum_elim_equiv_sigma_fin_succ ι n) (add_bounded_sub_properties S (nsmul_2 n S)) = nsmul_2 (n + 1) S := submodule_extensionality fun x => by
  rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_smul_fin_iff, mem_smul_fin_iff, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flat_commutes_with_sumSumSumComm : flat (equiv_index (Equiv.sumSumSumComm ι κ μ ν) (add_bounded_sub_properties Q (add_bounded_sub_properties V T'))) = add_bounded_sub_properties (flat Q) T' := submodule_extensionality fun x => by
  rw [mem_comap_sum_map_iff, mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff, mem_sup_sum_iff, mem_comap_sum_map_iff]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem commutes_with_sumSumSumComm : submodule_map_sum_elim_zero (equiv_index (Equiv.sumSumSumComm ι κ μ ν) (add_bounded_sub_properties Q (add_bounded_sub_properties V T'))) = add_bounded_sub_properties (submodule_map_sum_elim_zero Q) V := submodule_extensionality fun x => by
  rw [sub_sum_inl_mem_iff, mem_sup_sum_iff, sub_sum_inl_mem_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, boolean_component_weight⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [mem_reindex_iff_comp, mem_sup_sum_iff, mem_sup_sum_iff]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact boolean_component_weight
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem fromBlocks_submatrix_eq_sumSumSumComm : left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (left_inclusion_matrix ι κ) 0 0 (left_inclusion_matrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [left_inclusion_matrix, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem fromRows_mul_one_eq_self [DecidableEq ι] (t : Matrix κ ι ℤ) :
    left_inclusion_matrix κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, left_inclusion_matrix, Matrix.fromRows_apply_inl]

end submodule_reindex_membership
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
