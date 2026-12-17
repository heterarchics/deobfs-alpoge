module

public import Proofs.symplectic_lattice_reduction_2

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3

open Matrix

theorem int_identity_map_to_complex_eq_id {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem int_zero_map_to_complex_eq_zero {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem int_sub_map_to_complex {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem int_neg_map_to_complex {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem int_mul_map_to_complex {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def symplectic_block_upper_unipotent (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem symplectic_block_upper_unipotent_is_symplectic (g : ℕ) (k : ℤ) :
    symplectic_block_upper_unipotent g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [symplectic_block_upper_unipotent, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem aeval_translation_invariance_lattice_reduction_congruence : symplectic_shift_by_integer := by
  intro g k
  refine ⟨symplectic_block_upper_unipotent g k, symplectic_block_upper_unipotent_is_symplectic g k, fun τ => ?_⟩
  simp only [multiplicative_action_instance, index_one_index_type_constructors_3, symplectic_block_upper_unipotent, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, int_identity_map_to_complex_eq_id, int_zero_map_to_complex_eq_zero,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def symplectic_block_from_unit_matrix {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem symplectic_block_from_unit_matrix_is_symplectic {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    symplectic_block_from_unit_matrix U ∈ symplecticGroup (Fin g) ℤ := by
  rw [symplectic_block_from_unit_matrix, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem witt_vector_has_unit_coefficient : witt_vector_is_unit_coeff := by
  intro g U hU
  refine ⟨symplectic_block_from_unit_matrix U, symplectic_block_from_unit_matrix_is_symplectic U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← int_mul_map_to_complex, mul_nonsing_inv U hU, int_identity_map_to_complex_eq_id]
  simp only [multiplicative_action_instance, index_one_index_type_constructors_3, symplectic_block_from_unit_matrix, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, int_zero_map_to_complex_eq_zero, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def symplectic_single_entry_one (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem indicator_transpose_eq_self (g : ℕ) : (symplectic_single_entry_one g)ᵀ = symplectic_single_entry_one g := by
  simp [symplectic_single_entry_one, transpose_single]

theorem indicator_idempotent_lattice_reduction_congruence (g : ℕ) : symplectic_single_entry_one g * symplectic_single_entry_one g = symplectic_single_entry_one g := by
  simp [symplectic_single_entry_one]

def symplectic_block_matrix_lattice_reduction_congruence (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - symplectic_single_entry_one g) (-symplectic_single_entry_one g) (symplectic_single_entry_one g) (1 - symplectic_single_entry_one g)

theorem symplectic_block_matrix_membership (g : ℕ) : symplectic_block_matrix_lattice_reduction_congruence g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := indicator_idempotent_lattice_reduction_congruence g
  rw [symplectic_block_matrix_lattice_reduction_congruence, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, indicator_transpose_eq_self]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def row_zero_replace {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem indicator_map_to_complex_is_single (g : ℕ) : (symplectic_single_entry_one g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [symplectic_single_entry_one, single_apply, h]

theorem action_of_symplectic_block_on_tau {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    index_one_index_type_constructors_3 (symplectic_block_matrix_lattice_reduction_congruence g) τ = row_zero_replace τ := by
  have h1 : (1 - symplectic_single_entry_one g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [int_sub_map_to_complex, int_identity_map_to_complex_eq_id, indicator_map_to_complex_is_single]
  rw [index_one_index_type_constructors_3, symplectic_block_matrix_lattice_reduction_congruence, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, indicator_map_to_complex_is_single, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [row_zero_replace]
    · simp [row_zero_replace, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [row_zero_replace, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem row_zero_replace_determinant {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (row_zero_replace τ).det = τ 0 0 := by
  have hU : (row_zero_replace τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [row_zero_replace, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [row_zero_replace, Fin.succ_ne_zero]

theorem identity_minus_single_times_tau {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem inverse_times_row_zero_replace {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    schur_complement_lattice_reduction_congruence τ * row_zero_replace τ =
      (1 - symplectic_single_entry_one g).map ((↑) : ℤ → ℂ) * τ + (-symplectic_single_entry_one g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - symplectic_single_entry_one g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [int_sub_map_to_complex, int_identity_map_to_complex_eq_id, indicator_map_to_complex_is_single]
  have h2 : (-symplectic_single_entry_one g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [int_neg_map_to_complex, indicator_map_to_complex_is_single]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, identity_minus_single_times_tau, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [schur_complement_lattice_reduction_congruence, row_zero_replace, Fin.succ_ne_zero]
    field_simp
  · simp [schur_complement_lattice_reduction_congruence, row_zero_replace, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [schur_complement_lattice_reduction_congruence, row_zero_replace, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [schur_complement_lattice_reduction_congruence, row_zero_replace, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem symplectic_schur_complement_action_lattice_reduction_congruence_2 : symplectic_schur_complement_action_lattice_reduction_congruence_3 := by
  intro g
  refine ⟨symplectic_block_matrix_lattice_reduction_congruence g, symplectic_block_matrix_membership g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [action_of_symplectic_block_on_tau, row_zero_replace_determinant]
  · have differentiability_of_matrix_determinant : IsUnit (row_zero_replace τ).det := by
      rw [row_zero_replace_determinant]
      exact Ne.isUnit h
    rw [multiplicative_action_instance, action_of_symplectic_block_on_tau, symplectic_block_matrix_lattice_reduction_congruence, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← inverse_times_row_zero_replace τ h]
    exact mul_nonsing_inv_cancel_right _ _ differentiability_of_matrix_determinant

end iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3
