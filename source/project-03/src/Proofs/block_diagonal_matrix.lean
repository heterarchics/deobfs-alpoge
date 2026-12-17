module

public import Proofs.subobject_index_equivalence
public import Proofs.bounded_extension_property

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
namespace submodule_equiv_and_matrix
variable {A : adelic_structure} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev block_diagonal_matrix_submodule_equiv_and_matrix_2 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem block_diagonal_action_decomposition (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    base_tag_true A.M.W (matrix_map_int_to_ring ℚ (block_diagonal_matrix_submodule_equiv_and_matrix_2 n t)) x (k, j) = base_tag_true A.M.W (matrix_map_int_to_ring ℚ t) (fun i => x (i, j)) k := by
  simp [mulVec_apply_x, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem block_diagonal_sub_compatibility (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : mapped_sub (block_diagonal_matrix_submodule_equiv_and_matrix_2 n t) (power_two_le_n n S) = power_two_le_n n (mapped_sub t S) :=
  sub_ext_of_mem_iff fun x => by
    simp only [mem_sub_map, mem_sub_iSup]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (block_diagonal_action_decomposition n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [block_diagonal_action_decomposition]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem block_diagonal_injectivity (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (block_diagonal_matrix_submodule_equiv_and_matrix_2 n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem block_diagonal_log_bound_submodule_equiv_and_matrix_2 (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : block_diagonal_matrix_submodule_equiv_and_matrix_2 n t p q ≠ 0) : Real.log |(block_diagonal_matrix_submodule_equiv_and_matrix_2 n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem block_diagonal_complexity_scaling (n : ℕ) (t : Matrix κ ι ℤ) : row_support_log_sum (block_diagonal_matrix_submodule_equiv_and_matrix_2 n t) = n * row_support_log_sum t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => block_diagonal_matrix_submodule_equiv_and_matrix_2 n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold row_support_log_sum
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem rank_invariance_under_reindexing {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure t' (bounded_equiv e S) = A.total_log_prime_weighted_measure t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, total_log_prime_weighted_measure, smith_normal_form_submatrix_equiv]

theorem block_matrix_rank_additivity (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.total_log_prime_weighted_measure (Matrix.fromBlocks t 0 0 t') (sub_equiv_congr S S') = A.total_log_prime_weighted_measure t S + A.total_log_prime_weighted_measure t' S' := by
  simp only [total_log_prime_weighted_measure, smith_normal_form_block_diagonal, mul_add, ENNReal.tsum_add]

theorem smul_weighted_sum_eq_nsmul (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure (block_diagonal_matrix_submodule_equiv_and_matrix_2 n t) (power_two_le_n n S) = n * A.total_log_prime_weighted_measure t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.prime_local_relation_measure ℓ (block_diagonal_matrix_submodule_equiv_and_matrix_2 0 t) (power_two_le_n 0 S) = 0 :=
      valuation_of_inverse_zero ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [total_log_prime_weighted_measure, h]
  | succ n ih =>
    have h := rank_invariance_under_reindexing (sum_sigma_equiv_prod_fin_succ ι n) (sum_sigma_equiv_prod_fin_succ κ n) (t := Matrix.fromBlocks t 0 0 (block_diagonal_matrix_submodule_equiv_and_matrix_2 n t))
      (t' := block_diagonal_matrix_submodule_equiv_and_matrix_2 (n + 1) t) ?_ (sub_equiv_congr S (power_two_le_n n S))
    · rw [sub_equiv_succ_decompose fun _ => S, block_matrix_rank_additivity, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [sum_sigma_equiv_prod_fin_succ, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem smul_preserves_vanishing_submodule_equiv_and_matrix (n : ℕ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (power_two_le_n n S) := vanishing_finite_family fun _ => h

theorem structure_sigma_decomposition_and_lattice.bounded_transfer_along_equiv {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : structure_sigma_decomposition_and_lattice S S') {α s : ℝ} (hs : A.alpha_s_approximation_property S α s) :
    A.alpha_s_approximation_property S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.bounded_equiv e

theorem mulVec_bound_shift {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.alpha_s_approximation_property (power_two_le_n n (mapped_sub g S)) (α - r) s) :
    A.alpha_s_approximation_property (power_two_le_n n S) α (s + n * A.galois_action_hom g S - n * row_support_log_sum g) := by
  rw [← block_diagonal_sub_compatibility] at h
  have := alpha_s_approximation_property.encoding_to (α := α) (block_diagonal_injectivity n hg) (fun p q hpq => (block_diagonal_log_bound_submodule_equiv_and_matrix_2 n hr p q hpq).trans (by simp)) h
  rwa [smul_weighted_sum_eq_nsmul, block_diagonal_complexity_scaling, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 g hS)] at this

def smul_distrib_subset (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  bounded_equiv (Equiv.sumProdDistrib ι κ (Fin n)) (power_two_le_n n S)

theorem smul_distrib_equiv (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : structure_sigma_decomposition_and_lattice (power_two_le_n n S) (smul_distrib_subset n S) := ⟨_, rfl⟩

theorem smul_distrib_preserves_vanishing (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (smul_distrib_subset n S) :=
  vanishing_map_forward _ (smul_preserves_vanishing_submodule_equiv_and_matrix n h)

theorem smul_distrib_membership (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (smul_distrib_subset n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [smul_distrib_subset, mem_equiv_iff, mem_sub_iSup]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem flat_commutes_smul_distrib (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (smul_distrib_subset n S) = power_two_le_n n (flat S) :=
  sub_ext_of_mem_iff fun x => by simp only [sub_mem_sum_inr, smul_distrib_membership, mem_sub_iSup]

theorem commutes_smul_distrib (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : invariant_2 (smul_distrib_subset n S) = power_two_le_n n (invariant_2 S) :=
  sub_ext_of_mem_iff fun x => by
    simp only [mem_of_sum_iff, smul_distrib_membership, mem_sub_iSup]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem log_volume_scales_by_n (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) :
    A.galois_action_hom (left_inclusion_matrix _ _) (smul_distrib_subset n S) = n * A.galois_action_hom (left_inclusion_matrix ι κ) S := by
  rw [volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ (smul_distrib_preserves_vanishing n h)), volume_to_real_of_finite (matrix_weight_finite_submodule_elimination_and_entropy_2 _ h), smul_distrib_subset,
    rank_invariance_under_reindexing _ (.refl _) (t := block_diagonal_matrix_submodule_equiv_and_matrix_2 n (left_inclusion_matrix ι κ)), smul_weighted_sum_eq_nsmul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [left_inclusion_matrix, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [left_inclusion_matrix, Matrix.blockDiagonal_apply]

end submodule_equiv_and_matrix
end adelic_structure
end entropy_decomposition_determinant
