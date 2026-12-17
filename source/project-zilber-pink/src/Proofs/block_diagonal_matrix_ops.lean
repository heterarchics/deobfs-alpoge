import Proofs.block_matrix_sum_equiv

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.LT.block_matrix_bilinear
open Matrix Complex matrix_quadratic_form_bounds

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def avg_det [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem block_diag_top_left_entry (i : Fin m₁) (j : Fin n₁) : avg_det A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [avg_det]
@[simp] theorem block_diag_top_right_entry (i : Fin m₁) (j : Fin n₂) : avg_det A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [avg_det]
@[simp] theorem block_diag_bottom_left_entry (i : Fin m₂) (j : Fin n₁) : avg_det A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [avg_det]
@[simp] theorem block_diag_bottom_right_entry (i : Fin m₂) (j : Fin n₂) : avg_det A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [avg_det]
end D

section h_section_34
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem block_diag_matrix_extensionality {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem block_diag_mul_block_matrix_bilinear (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    avg_det A B * avg_det A' B' = avg_det (A * A') (B * B') := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem block_diag_sub_block_matrix_bilinear (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    avg_det A B - avg_det A' B' = avg_det (A - A') (B - B') := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp
theorem block_diag_add_block_matrix_bilinear (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    avg_det A B + avg_det A' B' = avg_det (A + A') (B + B') := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp
theorem block_diag_neg_block_matrix_bilinear (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -avg_det A B = avg_det (-A) (-B) := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp
theorem kron_smul_comm (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • avg_det A B = avg_det (c • A) (c • B) := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp
theorem kron_transpose (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (avg_det A B)ᵀ = avg_det Aᵀ Bᵀ := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp
theorem kron_one : (avg_det (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [avg_det, fromBlocks_one]
theorem kron_map {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (avg_det A B).map f = avg_det (A.map f) (B.map f) := by
  apply block_diag_matrix_extensionality <;> intro i j <;> simp [hf]
end h_section_34

section section_name_30
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem kron_inv (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (avg_det A B)⁻¹ = avg_det A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [block_diag_mul_block_matrix_bilinear, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, kron_one]
end section_name_30

end theta_series_lie_algebra.LT.block_matrix_bilinear
