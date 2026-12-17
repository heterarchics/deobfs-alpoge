module

public import Proofs.matrix_prime_defect

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
namespace submodule_reindex_membership
variable {A : adelic_structure} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem sub_ext_of_mem_iff {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem equiv_matrix_vec_mul (e : ι ≃ κ) (x : ι → A.M.W) : entropy_decomposition_determinant.base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [entropy_decomposition_determinant.base_tag_true, equivalence_permutation_matrix, ← Equiv.eq_symm_apply]

theorem sum_inl_reindex (x : ι ⊕ κ → A.M.W) : entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (left_inclusion_matrix ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [entropy_decomposition_determinant.base_tag_true, left_inclusion_matrix]

omit [Fintype ι] in
theorem sum_inr_reindex (x : κ → A.M.W) : entropy_decomposition_determinant.base_tag_true A.M.W (matrix_map_int_to_ring ℚ (right_inclusion_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [entropy_decomposition_determinant.base_tag_true, right_inclusion_matrix, Sum.inr.injEq]

theorem mem_submodule_bot_iff {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem mem_sup_sum_iff {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (sub_equiv_congr S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem mem_equiv_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (bounded_equiv e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [equiv_matrix_vec_mul]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [equiv_matrix_vec_mul]; funext k; simp⟩

theorem sub_mem_sum_inr {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← sum_inr_reindex]
  rfl

theorem mem_of_sum_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (invariant_2 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [sum_inl_reindex, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [sum_inl_reindex]; rfl⟩

theorem mem_iInf_iff_forall_mem {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem pi_sub_mem_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (matrix_step_filtration_foundations.singletons_iInf U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [matrix_step_filtration_foundations.singletons_iInf, mem_iInf_iff_forall_mem]
  refine forall_congr' fun j => ?_
  change entropy_decomposition_determinant.base_tag_true A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [entropy_decomposition_determinant.base_tag_true]

theorem mem_fin_pi_submodule_iff {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (power_two_le_n n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [power_two_le_n, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem equiv_refl_map : bounded_equiv (Equiv.refl ι) S = S := sub_ext_of_mem_iff fun _ => mem_equiv_iff

theorem equiv_trans_map (e : ι ≃ κ) (f : κ ≃ μ) : bounded_equiv (e.trans f) S = bounded_equiv f (bounded_equiv e S) :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff]; rfl

theorem equiv_submodule_symm {e : ι ≃ κ} (h : bounded_equiv e S = T) : bounded_equiv e.symm T = S := by
  rw [← h, ← equiv_trans_map, Equiv.self_trans_symm, equiv_refl_map]

theorem sum_congr_map {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    bounded_equiv (e.sumCongr f) (sub_equiv_congr S T) = sub_equiv_congr (bounded_equiv e S) (bounded_equiv f T) :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; rfl

theorem equiv_submodule_sumComm : bounded_equiv (Equiv.sumComm ι κ) (sub_equiv_congr S T) = sub_equiv_congr T S :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; exact and_comm

theorem subspace_assoc_reindex : bounded_equiv (Equiv.sumAssoc ι κ μ) (sub_equiv_congr (sub_equiv_congr S T) V) = sub_equiv_congr S (sub_equiv_congr T V) :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; exact and_assoc

def sum_rotate_equiv (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem equiv_submodule_sum_rotate : bounded_equiv (sum_rotate_equiv ι κ μ) (sub_equiv_congr S (sub_equiv_congr T V)) = sub_equiv_congr T (sub_equiv_congr S V) :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff]; exact and_left_comm

theorem map_sum_empty_eq_id [IsEmpty κ] : bounded_equiv (Equiv.sumEmpty ι κ) (sub_equiv_congr S T) = S := by
  refine sub_ext_of_mem_iff fun x => ?_
  rw [mem_equiv_iff, mem_sup_sum_iff, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem submodule_eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine sub_ext_of_mem_iff fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem map_sum_elim_distributes (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf (Sum.elim U U') = sub_equiv_congr (matrix_step_filtration_foundations.singletons_iInf U) (matrix_step_filtration_foundations.singletons_iInf U') :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_sup_sum_iff, pi_sub_mem_iff, Sum.forall]; rfl

theorem map_equiv_reindex (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : bounded_equiv e (matrix_step_filtration_foundations.singletons_iInf U) = matrix_step_filtration_foundations.singletons_iInf (U ∘ e.symm) := by
  refine sub_ext_of_mem_iff fun x => ?_
  simp only [mem_equiv_iff, pi_sub_mem_iff]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem pi_unit_const (U : A.M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf (fun _ : Unit => U) = U := by
  refine sub_ext_of_mem_iff fun x => ?_
  rw [pi_sub_mem_iff, Unique.forall_iff]

theorem map_bot_family_eq_bot : matrix_step_filtration_foundations.singletons_iInf (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine sub_ext_of_mem_iff fun x => ?_
  simp only [pi_sub_mem_iff, mem_submodule_bot_iff, funext_iff, Pi.zero_apply, forall_const]

def sum_elim_equiv_sigma_fin_succ (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem map_fin_succ_decomposition (n : ℕ) : bounded_equiv (sum_elim_equiv_sigma_fin_succ ι n) (sub_equiv_congr S (power_two_le_n n S)) = power_two_le_n (n + 1) S :=
  sub_ext_of_mem_iff fun _ => by simp only [mem_equiv_iff, mem_sup_sum_iff, mem_fin_pi_submodule_iff, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flat_comm_sum_sum_sum : flat (bounded_equiv (Equiv.sumSumSumComm ι κ μ ν) (sub_equiv_congr Q (sub_equiv_congr V T'))) = sub_equiv_congr (flat Q) T' := by
  refine sub_ext_of_mem_iff fun x => ?_
  simp only [sub_mem_sum_inr, mem_equiv_iff, mem_sup_sum_iff]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem invariant_commutes_with_sum_sum_sum_reassociation : invariant_2 (bounded_equiv (Equiv.sumSumSumComm ι κ μ ν) (sub_equiv_congr Q (sub_equiv_congr V T'))) = sub_equiv_congr (invariant_2 Q) V := by
  refine sub_ext_of_mem_iff fun x => ?_
  simp only [mem_of_sum_iff, mem_equiv_iff, mem_sup_sum_iff]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem indicator_sum_sum_sum_blocks : left_inclusion_matrix (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (left_inclusion_matrix ι κ) 0 0 (left_inclusion_matrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [left_inclusion_matrix, Sum.inl.injEq, Sum.inr.injEq]

theorem indicator_mul_from_rows [DecidableEq ι] (t : Matrix κ ι ℤ) :
    left_inclusion_matrix κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [left_inclusion_matrix, Matrix.mul_apply]

end submodule_reindex_membership
end adelic_structure
end entropy_decomposition_determinant
