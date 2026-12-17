module
public import Proofs.symplectic_action_blocks
public import Proofs.schur_complement_transform
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def block_matrix_with_k (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def symplectic_block_matrix_gaussian_theta_transformations_3 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def elementary_block_matrix (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma single_map_int_to_complex {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma single_mul_single_zero_zero_one {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem shear_matrix_is_symplectic (k : ℤ) : block_matrix_with_k g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [block_matrix_with_k, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem shear_matrix_action_on_tau (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    symplectic_action (block_matrix_with_k g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [symplectic_action, matrix_lower_left_times_tau_plus_lower_right, block_matrix_with_k, single_map_int_to_complex]

private lemma unit_det_integer_inverse_maps_to_complex_inverse {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem block_matrix_is_symplectic_gaussian_theta_transformations {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    symplectic_block_matrix_gaussian_theta_transformations_3 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [symplectic_block_matrix_gaussian_theta_transformations_3, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem block_symplectic_action_on_tau {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplectic_action (symplectic_block_matrix_gaussian_theta_transformations_3 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [symplectic_action, matrix_lower_left_times_tau_plus_lower_right, symplectic_block_matrix_gaussian_theta_transformations_3, unit_det_integer_inverse_maps_to_complex_inverse hU, Matrix.transpose_map]

theorem specific_matrix_is_symplectic : elementary_block_matrix g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [elementary_block_matrix, SymplecticGroup.fromBlocks_mem_iff]
  have hE := single_mul_single_zero_zero_one (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma specific_symplectic_action_formula (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrix_lower_left_times_tau_plus_lower_right (elementary_block_matrix g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrix_lower_left_times_tau_plus_lower_right, elementary_block_matrix, single_map_int_to_complex, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrix_lower_left_times_tau_plus_lower_right, elementary_block_matrix, single_map_int_to_complex, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma specific_symplectic_block_product_formula (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (elementary_block_matrix g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (elementary_block_matrix g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [elementary_block_matrix, single_map_int_to_complex, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [elementary_block_matrix, single_map_int_to_complex, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem specific_symplectic_action_determinant (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrix_lower_left_times_tau_plus_lower_right (elementary_block_matrix g) τ).det = τ 0 0 := by
  rw [specific_symplectic_action_formula, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem specific_symplectic_action_equals {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    symplectic_action (elementary_block_matrix g) τ = matrix_invert_step τ := by
  have det_bound_divisibility : IsUnit (matrix_lower_left_times_tau_plus_lower_right (elementary_block_matrix g) τ).det := by
    rw [specific_symplectic_action_determinant]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : matrix_invert_step τ * matrix_lower_left_times_tau_plus_lower_right (elementary_block_matrix g) τ =
      (elementary_block_matrix g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (elementary_block_matrix g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [specific_symplectic_action_formula, specific_symplectic_block_product_formula]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [matrix_invert_step, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [symplectic_action, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ det_bound_divisibility]

end bounded_height_framework.gaussian_theta_transformations
