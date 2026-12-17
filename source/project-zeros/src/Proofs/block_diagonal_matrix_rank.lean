module

public import Proofs.submodule_equiv_reindex
public import Proofs.subadditive_boundedness

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
namespace submodule_equiv_and_matrix
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev block_diagonal_matrix_submodule_equiv_and_matrix_3 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ :=
  Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem block_diagonal_mulVec_decompose (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    base_tag_true A.M.W (matrix_map_int_to_ring ℚ (block_diagonal_matrix_submodule_equiv_and_matrix_3 n t)) x (k, j) = base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) (fun i => x (i, j)) k := by
  simp [entropy_decomposition_determinant.mulVec_apply_x, block_diagonal_matrix_submodule_equiv_and_matrix_3, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem block_diagonal_sub_commute (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    g_S_bound (block_diagonal_matrix_submodule_equiv_and_matrix_3 n t) (nsmul_2 n S) = nsmul_2 n (g_S_bound t S) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (block_diagonal_mulVec_decompose ..).symm⟩
  · intro h
    choose x hx hy using h
    exact ⟨fun p => x p.2 p.1, hx, funext fun p => (block_diagonal_mulVec_decompose ..).trans (congrFun (hy p.2) p.1)⟩

omit [Fintype κ] in
theorem block_diagonal_injective_mulVec (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (block_diagonal_matrix_submodule_equiv_and_matrix_3 n t).mulVec := by
  intro v w h
  funext ⟨i, j⟩
  exact congrFun (ht (funext fun k => by
    simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      using congrFun h (k, j))) i

omit [Fintype ι] [Fintype κ] in
theorem block_diagonal_log_bound_submodule_equiv_and_matrix_3 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ}
    (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q) (h : block_diagonal_matrix_submodule_equiv_and_matrix_3 n t p q ≠ 0) :
    Real.log |(block_diagonal_matrix_submodule_equiv_and_matrix_3 n t p q : ℝ)| ≤ r := by
  simp only [block_diagonal_matrix_submodule_equiv_and_matrix_3, Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

theorem block_diagonal_rank_scales (n : ℕ) (t : Matrix κ ι ℤ) : row_support_log_sum (block_diagonal_matrix_submodule_equiv_and_matrix_3 n t) = n * row_support_log_sum t := by
  rw [row_support_log_sum, row_support_log_sum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.card_filter, Fintype.sum_prod_type, block_diagonal_matrix_submodule_equiv_and_matrix_3, Matrix.blockDiagonal_apply, ite_and]

theorem rank_invariant_under_index_equiv_submodule_equiv_and_matrix {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ')
    {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure t' (equiv_index e S) = A.total_log_prime_weighted_measure t S := by
  obtain rfl : t' = t.submatrix f.symm e.symm := by
    ext k i
    simpa using h (f.symm k) (e.symm i)
  simp [matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, matroid_structure_entropy_decomposition_determinant_3.measure_submatrix_equiv_invariant]

theorem rank_additive_for_block_matrix (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.total_log_prime_weighted_measure (Matrix.fromBlocks t 0 0 t') (add_bounded_sub_properties S S') = A.total_log_prime_weighted_measure t S + A.total_log_prime_weighted_measure t' S' := by
  simp [matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, matroid_structure_entropy_decomposition_determinant_3.measure_block_diag_add, mul_add, ENNReal.tsum_add]

theorem block_diagonal_rank_multiplies (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure (block_diagonal_matrix_submodule_equiv_and_matrix_3 n t) (nsmul_2 n S) = n * A.total_log_prime_weighted_measure t S := by
  induction n with
  | zero =>
    classical
    have h0 : (0 : Matrix (ι × Fin 0) (κ × Fin 0) ℤ) * block_diagonal_matrix_submodule_equiv_and_matrix_3 0 t = 1 := Subsingleton.elim _ _
    simp [matroid_structure_entropy_decomposition_determinant_3.total_log_prime_weighted_measure, matroid_structure_entropy_decomposition_determinant_3.measure_right_inverse_eq_zero _ h0]
  | succ n ih =>
    let E := fun μ : Type => (⟨Sum.elim (·, 0) fun p => (p.1, p.2.succ),
      fun p => p.2.cases (.inl p.1) fun j => .inr (p.1, j), by rintro (_ | _) <;> rfl,
      fun ⟨_, j⟩ => j.cases rfl fun _ => rfl⟩ : μ ⊕ μ × Fin n ≃ μ × Fin (n + 1))
    have hE : equiv_index (E ι) (add_bounded_sub_properties S (nsmul_2 n S)) = nsmul_2 (n + 1) S := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
      simp only [submodule_equiv_and_matrix.mem_reindex_iff_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, submodule_equiv_and_matrix.mem_sub_iSup, Fin.forall_fin_succ]
      rfl
    rw [← hE, rank_invariant_under_index_equiv_submodule_equiv_and_matrix (E ι) (E κ) (t := Matrix.fromBlocks t 0 0 (block_diagonal_matrix_submodule_equiv_and_matrix_3 n t)) ?_, rank_additive_for_block_matrix, ih]
    · push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [E, block_diagonal_matrix_submodule_equiv_and_matrix_3, Matrix.blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

theorem block_lift_preserves_property (n : ℕ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (nsmul_2 n S) :=
  matroid_structure_entropy_decomposition_determinant_3.sub_preserves fun _ => h

theorem matroid_isomorphism.rank_bound_transfer_across_equivalence {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : matroid_isomorphism S S') {α s : ℝ}
    (hs : A.sub_additive_bound S α s) : A.sub_additive_bound S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.equiv_index e

theorem mulvec_shift_bound {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    (hS : A.sub_module_closure_inductive S) {r : ℝ} (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.sub_additive_bound (nsmul_2 n (g_S_bound g S)) (α - r) s) :
    A.sub_additive_bound (nsmul_2 n S) α (s + n * A.delta_i g S - n * row_support_log_sum g) := by
  rw [← block_diagonal_sub_commute] at h
  have := sub_additive_bound.matrix_row_entry (α := α) (block_diagonal_injective_mulVec n hg) (by simpa using block_diagonal_log_bound_submodule_equiv_and_matrix_3 n hr) h
  rwa [block_diagonal_rank_multiplies, block_diagonal_rank_scales, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← matroid_structure_entropy_decomposition_determinant_3.eq_toReal (matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 g hS)] at this

def smul_distrib_subset (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  equiv_index (Equiv.sumProdDistrib ι κ (Fin n)) (nsmul_2 n S)

theorem flat_expand_commute (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : matroid_isomorphism (nsmul_2 n S) (smul_distrib_subset n S) :=
  ⟨_, rfl⟩

theorem expand_preserves_property (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (smul_distrib_subset n S) :=
  matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ (block_lift_preserves_property n h)

theorem expand_membership_iff (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W)
    (z : κ × Fin n → A.M.W) : Sum.elim x z ∈ (smul_distrib_subset n S).1 ↔
      ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  simp only [smul_distrib_subset, submodule_equiv_and_matrix.mem_reindex_iff_comp, submodule_equiv_and_matrix.mem_sub_iSup]
  congr! 2
  ext (_ | _) <;> rfl

theorem flat_expand_eq (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (smul_distrib_subset n S) = nsmul_2 n (flat S) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    simp only [submodule_equiv_and_matrix.mem_comap_sum_map_iff, expand_membership_iff, submodule_equiv_and_matrix.mem_sub_iSup]

theorem expand_eq (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) :
    submodule_map_sum_elim_zero (smul_distrib_subset n S) = nsmul_2 n (submodule_map_sum_elim_zero S) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
    rw [submodule_equiv_and_matrix.mem_map_iff_exists]
    simp only [smul_distrib_subset, submodule_equiv_and_matrix.mem_reindex_iff_comp, submodule_equiv_and_matrix.mem_sub_iSup]
    simp only [submodule_equiv_and_matrix.mem_map_iff_exists, submodule_equiv_and_matrix.sum_inl_reindex_eq_inl_comp]
    refine ⟨fun ⟨y, hy, hx⟩ j => ⟨_, hy j, hx ▸ rfl⟩, fun h => ?_⟩
    choose w hw hx using h
    exact ⟨Sum.elim (fun p => w p.2 (.inl p.1)) fun p => w p.2 (.inr p.1),
      fun j => by convert hw j using 1; ext (_ | _) <;> rfl, funext fun p => congrFun (hx p.2) p.1⟩

theorem dimension_expand_scales (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) :
    A.delta_i (left_inclusion_matrix _ _) (smul_distrib_subset n S) = n * A.delta_i (left_inclusion_matrix ι κ) S := by
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_toReal (matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 _ (expand_preserves_property n h)), smul_distrib_subset,
    rank_invariant_under_index_equiv_submodule_equiv_and_matrix (Equiv.sumProdDistrib _ _ _) (.refl _) (t := block_diagonal_matrix_submodule_equiv_and_matrix_3 n (left_inclusion_matrix ι κ)) ?_, block_diagonal_rank_multiplies]
  · simp [matroid_structure_entropy_decomposition_determinant_3.eq_toReal (matroid_structure_entropy_decomposition_determinant_3.matrix_weight_finite_submodule_elimination_and_entropy_3 _ h)]
  rintro ⟨a, j⟩ ⟨b | b, j'⟩ <;> simp only [left_inclusion_matrix, block_diagonal_matrix_submodule_equiv_and_matrix_3, Matrix.blockDiagonal_apply] <;>
    split_ifs <;> simp_all [Equiv.sumProdDistrib]

end submodule_equiv_and_matrix
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
