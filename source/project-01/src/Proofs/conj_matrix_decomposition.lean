import Proofs.empty_module_27

namespace matrix_quadratic_forms_2

open bounded_height_framework_2.gaussian_theta_transformations Matrix

variable {g : ℕ}

noncomputable def symm_weighted_entry (Z : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def conj_matrix (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (upper_triangle_indices g) (upper_triangle_indices g) ℂ :=
  of fun q p => symm_weighted_entry (A * symmetric_single_entry_matrix p * Aᵀ) q

theorem conj_is_symm (p : upper_triangle_indices g) : (symmetric_single_entry_matrix p).IsSymm := by
  simp [symmetric_single_entry_matrix, Matrix.IsSymm, add_comm]

theorem conj_orthogonality (p q : upper_triangle_indices g) :
    symm_weighted_entry (symmetric_single_entry_matrix p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [symm_weighted_entry, symmetric_single_entry_matrix, Matrix.add_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

theorem symm_decomposition {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, symm_weighted_entry Z p • symmetric_single_entry_matrix p = Z := by
  have key : ∀ q : upper_triangle_indices g, (∑ p, symm_weighted_entry Z p • symmetric_single_entry_matrix p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, symm_weighted_entry Z p * symm_weighted_entry (symmetric_single_entry_matrix p) q = symm_weighted_entry Z q
      simp [conj_orthogonality]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (symm_weighted_entry Z p * ·) ((conj_is_symm p).apply j i)

theorem conj_matrix_expansion (A : Matrix (Fin g) (Fin g) ℂ) (p : upper_triangle_indices g) :
    ∑ q, conj_matrix A q p • symmetric_single_entry_matrix q = A * symmetric_single_entry_matrix p * Aᵀ :=
  symm_decomposition (by simp [Matrix.IsSymm, (conj_is_symm p).eq, Matrix.mul_assoc])

theorem conj_matrix_multiplicative (A B : Matrix (Fin g) (Fin g) ℂ) :
    conj_matrix (A * B) = conj_matrix A * conj_matrix B := by
  ext q p
  have : A * B * symmetric_single_entry_matrix p * (A * B)ᵀ = A * (B * symmetric_single_entry_matrix p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [conj_matrix, of_apply, this, ← conj_matrix_expansion, Matrix.mul_sum, Matrix.sum_mul, symm_weighted_entry,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

theorem diagonal_mul_map_diagonal (d : Fin g → ℂ) :
    conj_matrix (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : conj_matrix (diagonal d) q p = d q.1.1 * d q.1.2 * symm_weighted_entry (symmetric_single_entry_matrix p) q := by
    simp only [conj_matrix, of_apply, symm_weighted_entry, diagonal_transpose, mul_diagonal, diagonal_mul]
    ring
  simp [this, conj_orthogonality, diagonal_apply, eq_comm]

theorem prod_pair_mul_pow (d : Fin g → ℂ) : ∏ p : upper_triangle_indices g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) : ∏ p : upper_triangle_indices g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) : ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_eq_det_pow (A : Matrix (Fin g) (Fin g) ℂ) : (conj_matrix A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (conj_matrix (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [diagonal_mul_map_diagonal, det_diagonal, det_diagonal, prod_pair_mul_pow]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (conj_matrix (A * B)).det = (conj_matrix A).det * (conj_matrix B).det := by
    rw [conj_matrix_multiplicative, det_mul]
  refine diagonal_transvection_induction (fun A => (conj_matrix A).det = A.det ^ (g + 1)) A (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one, hd] at h₁
  have h₂ : (conj_matrix (transvection i j c)).det ≠ 0 := left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (conj_matrix (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (conj_matrix A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_symm_pairs (g : ℕ) : Fintype.card (upper_triangle_indices g) = g * (g + 1) / 2 := by
  have h := prod_pair_mul_pow (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (upper_triangle_indices g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

theorem dot_product_twice (u : Fin g → ℂ) (p : upper_triangle_indices g) :
    u ⬝ᵥ symmetric_single_entry_matrix p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [symmetric_single_entry_matrix, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem exists_matrix_factorization_matrix_quadratic_forms (A : Matrix (Fin g) (Fin g) ℂ) : ∃ B : Matrix (upper_triangle_indices g) (upper_triangle_indices g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : upper_triangle_indices g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : upper_triangle_indices g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_eq_det_pow A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← dot_product_twice, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← conj_matrix_expansion, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, dot_product_twice, smul_eq_mul]
  ring

end matrix_quadratic_forms_2
