module
public import Proofs.symplectic_reduction_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

variable {g : ℕ}

theorem symplectic_from_blocks {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    fromBlocks γ.toBlocks₁₁ γ.toBlocks₁₂ γ.toBlocks₂₁ γ.toBlocks₂₂ ∈ symplecticGroup (Fin g) ℤ := by
  rw [fromBlocks_toBlocks]
  exact hγ

theorem symplectic_block_identities_gaussian_theta_transformations_3 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1 ∧
      A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1 := by
  have ht : fromBlocks Aᵀ Cᵀ Bᵀ Dᵀ ∈ symplecticGroup (Fin g) ℤ := by
    rw [← fromBlocks_transpose]
    exact SymplecticGroup.transpose_mem h
  obtain ⟨a₁, a₂, a₃⟩ := SymplecticGroup.fromBlocks_mem_iff.1 h
  obtain ⟨b₁, b₂, b₃⟩ := SymplecticGroup.fromBlocks_mem_iff.1 ht
  simp only [transpose_transpose] at b₁ b₂ b₃
  exact ⟨a₁, a₂, a₃, b₁, b₂, b₃⟩

theorem symplectic_transpose_identity {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) : Dᵀ * A - Bᵀ * C = 1 := by
  have h₃ := (symplectic_block_identities_gaussian_theta_transformations_3 h).2.2.1
  have := congrArg transpose h₃
  simpa [transpose_sub, transpose_mul] using this

private lemma dot_product_matrix_mul_assoc (M N : Matrix (Fin g) (Fin g) ℤ) (v w : Fin g → ℤ) :
    v ⬝ᵥ (M * N) *ᵥ w = (Mᵀ *ᵥ v) ⬝ᵥ (N *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem symmetric_quadratic_form_parity {S : Matrix (Fin g) (Fin g) ℤ} (hS : S.IsSymm)
    (x : Fin g → ℤ) : ∃ k : ℤ, x ⬝ᵥ S *ᵥ x = (fun i => S i i) ⬝ᵥ x + 2 * k := by
  classical
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then S i j else 0 with hU
  have hSU : S = U + Uᵀ + diagonal (fun i => S i i) := by
    ext i j
    simp only [hU, Matrix.add_apply, transpose_apply, of_apply, diagonal_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le, hS.apply i j]
  have hT : x ⬝ᵥ Uᵀ *ᵥ x = x ⬝ᵥ U *ᵥ x := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hD : x ⬝ᵥ diagonal (fun i => S i i) *ᵥ x = ∑ i, S i i * (x i * x i) := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hq : x ⬝ᵥ S *ᵥ x = 2 * (x ⬝ᵥ U *ᵥ x) + ∑ i, S i i * (x i * x i) := by
    conv_lhs => rw [hSU]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hT, hD]
    ring
  obtain ⟨r, hr⟩ : Even (∑ i, S i i * (x i * (x i - 1))) :=
    Finset.even_sum _ fun i _ => (Int.even_mul_pred_self (x i)).mul_left _
  have hsplit : ∑ i, S i i * (x i * x i) =
      (fun i => S i i) ⬝ᵥ x + ∑ i, S i i * (x i * (x i - 1)) := by
    simp only [dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨x ⬝ᵥ U *ᵥ x + r, ?_⟩
  rw [hq, hsplit, hr]
  ring

theorem symplectic_quadratic_identity_A {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    (A *ᵥ n) ⬝ᵥ (C * Dᵀ) *ᵥ (A *ᵥ n) + (C *ᵥ n) ⬝ᵥ (A * Bᵀ) *ᵥ (C *ᵥ n) =
      n ⬝ᵥ (Aᵀ * C) *ᵥ n + 2 * ((C *ᵥ n) ⬝ᵥ (A * Bᵀ) *ᵥ (C *ᵥ n)) := by
  obtain ⟨h₁, -, -, -, -, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 h
  have h₄ : Dᵀ * A = 1 + Bᵀ * C := by
    rw [← symplectic_transpose_identity h]; abel
  rw [dot_product_matrix_mul_assoc C Dᵀ, dot_product_matrix_mul_assoc A Bᵀ]
  simp only [mulVec_mulVec]
  rw [h₄, ← h₁, add_mulVec, one_mulVec, dotProduct_add, dotProduct_comm ((Aᵀ * C) *ᵥ n) n]
  ring

theorem symplectic_quadratic_identity_B {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    (B *ᵥ n) ⬝ᵥ (C * Dᵀ) *ᵥ (B *ᵥ n) + (D *ᵥ n) ⬝ᵥ (A * Bᵀ) *ᵥ (D *ᵥ n) =
      n ⬝ᵥ (Bᵀ * D) *ᵥ n + 2 * ((Cᵀ *ᵥ (B *ᵥ n)) ⬝ᵥ (Bᵀ * D) *ᵥ n) := by
  obtain ⟨-, h₂, h₃, -, -, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 h
  have h₄ : Aᵀ * D = 1 + Cᵀ * B := by
    rw [← h₃]; abel
  rw [dot_product_matrix_mul_assoc C Dᵀ, dot_product_matrix_mul_assoc A Bᵀ]
  simp only [mulVec_mulVec]
  rw [h₄, ← h₂, add_mulVec, one_mulVec, add_dotProduct, dotProduct_comm n ((Bᵀ * D) *ᵥ n)]
  ring

private lemma transpose_mulVec_single (M : Matrix (Fin g) (Fin g) ℤ) (d : Fin g → ℤ) (j : Fin g) :
    (Mᵀ *ᵥ d) j = d ⬝ᵥ (M *ᵥ Pi.single j 1) := by
  rw [mulVec_single_one, dotProduct_comm]
  rfl

theorem symplectic_diagonal_parity_A {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    ∃ k : Fin g → ℤ, Aᵀ *ᵥ (fun i => (C * Dᵀ) i i) + Cᵀ *ᵥ (fun i => (A * Bᵀ) i i) =
      (fun i => (Aᵀ * C) i i) + 2 • k := by
  obtain ⟨h₁, -, -, hAB, hCD, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 h
  have h_is_symm_4 : (C * Dᵀ).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_transpose]; exact hCD.symm
  have h_symm_product : (A * Bᵀ).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_transpose]; exact hAB.symm
  have h_ac_symm : (Aᵀ * C).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_transpose]; exact h₁.symm
  have key : ∀ j : Fin g, ∃ k : ℤ, (Aᵀ *ᵥ (fun i => (C * Dᵀ) i i)) j +
      (Cᵀ *ᵥ (fun i => (A * Bᵀ) i i)) j = (Aᵀ * C) j j + 2 * k := by
    intro j
    set n : Fin g → ℤ := Pi.single j 1
    obtain ⟨k₁, hk₁⟩ := symmetric_quadratic_form_parity h_is_symm_4 (A *ᵥ n)
    obtain ⟨k₂, hk₂⟩ := symmetric_quadratic_form_parity h_symm_product (C *ᵥ n)
    obtain ⟨k₃, hk₃⟩ := symmetric_quadratic_form_parity h_ac_symm n
    have fiber_product_construction := symplectic_quadratic_identity_A h n
    have hn : (fun i => (Aᵀ * C) i i) ⬝ᵥ n = (Aᵀ * C) j j := by
      simp [n, dotProduct_single]
    rw [transpose_mulVec_single, transpose_mulVec_single]
    refine ⟨k₃ + (C *ᵥ n) ⬝ᵥ (A * Bᵀ) *ᵥ (C *ᵥ n) - k₁ - k₂, ?_⟩
    rw [← hn]
    linear_combination fiber_product_construction - hk₁ - hk₂ + hk₃
  choose k hk using key
  exact ⟨k, funext fun j => by simpa using hk j⟩

theorem symplectic_diagonal_parity_B {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    ∃ k : Fin g → ℤ, Bᵀ *ᵥ (fun i => (C * Dᵀ) i i) + Dᵀ *ᵥ (fun i => (A * Bᵀ) i i) +
      (fun i => (Bᵀ * D) i i) = 2 • k := by
  obtain ⟨-, h₂, -, hAB, hCD, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 h
  have h_is_symm_4 : (C * Dᵀ).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_transpose]; exact hCD.symm
  have h_symm_product : (A * Bᵀ).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_transpose]; exact hAB.symm
  have h_btd_symm : (Bᵀ * D).IsSymm := by
    unfold IsSymm; rw [transpose_mul, transpose_transpose]; exact h₂.symm
  have key : ∀ j : Fin g, ∃ k : ℤ, (Bᵀ *ᵥ (fun i => (C * Dᵀ) i i)) j +
      (Dᵀ *ᵥ (fun i => (A * Bᵀ) i i)) j + (Bᵀ * D) j j = 2 * k := by
    intro j
    set n : Fin g → ℤ := Pi.single j 1
    obtain ⟨k₁, hk₁⟩ := symmetric_quadratic_form_parity h_is_symm_4 (B *ᵥ n)
    obtain ⟨k₂, hk₂⟩ := symmetric_quadratic_form_parity h_symm_product (D *ᵥ n)
    obtain ⟨k₃, hk₃⟩ := symmetric_quadratic_form_parity h_btd_symm n
    have fiber_product_construction := symplectic_quadratic_identity_B h n
    have hn : (fun i => (Bᵀ * D) i i) ⬝ᵥ n = (Bᵀ * D) j j := by
      simp [n, dotProduct_single]
    rw [transpose_mulVec_single, transpose_mulVec_single]
    refine ⟨n ⬝ᵥ (Bᵀ * D) *ᵥ n + (Cᵀ *ᵥ (B *ᵥ n)) ⬝ᵥ (Bᵀ * D) *ᵥ n - k₁ - k₂ - k₃, ?_⟩
    rw [← hn]
    linear_combination fiber_product_construction - hk₁ - hk₂ - hk₃
  choose k hk using key
  exact ⟨k, funext fun j => by simpa using hk j⟩

end bounded_height_framework_2.gaussian_theta_transformations
