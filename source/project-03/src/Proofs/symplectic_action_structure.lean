module
public import Proofs.automorphism_transform_laws
public import Proofs.gaussian_theta_shift_perm
public import Proofs.integer_conjugation_theta
public import Proofs.schur_complement_symmetry
public import Proofs.symplectic_block_action
public import Proofs.symplectic_det_lower_bound
public import Proofs.symplectic_block_matrices

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

structure symplectic_action_structure (g M : ℕ) extends automorphism_data_structure g M where
  matrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ
  h_symplectic_2 : matrix ∈ symplecticGroup (Fin g) ℤ
  extend_agrees_on_subring : ∀ τ, symmetric_positive_definite_imag τ → act τ = symplectic_action matrix τ

def symplectic_action_structure.Le_refl (g M : ℕ) : symplectic_action_structure g M :=
  { automorphism_data_structure.Le_refl g M with
    matrix := 1
    h_symplectic_2 := one_mem _
    extend_agrees_on_subring := fun τ _ => by
      show τ = _
      rw [symplectic_action, matrix_lower_left_times_tau_plus_lower_right,
        show (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
      simp }

def symplectic_action_structure.comp {M : ℕ} (Γ₂ Γ₁ : symplectic_action_structure g M) : symplectic_action_structure g M :=
  { Γ₂.toautomorphism_data_structure.comp Γ₁.toautomorphism_data_structure with
    matrix := Γ₂.matrix * Γ₁.matrix
    h_symplectic_2 := mul_mem Γ₂.h_symplectic_2 Γ₁.h_symplectic_2
    extend_agrees_on_subring := fun τ hτ => by
      show Γ₂.act (Γ₁.act τ) = _
      rw [Γ₁.extend_agrees_on_subring τ hτ, Γ₂.extend_agrees_on_subring _ (symplectic_action_preserves_siegel_upper_half_space Γ₁.h_symplectic_2 hτ), action_composition_symplectic Γ₁.h_symplectic_2 _ hτ] }

theorem symplectic_action_structure.comp_act_is_comp {M : ℕ} (Γ₂ Γ₁ : symplectic_action_structure g M) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (Γ₂.comp Γ₁).act τ = Γ₂.act (Γ₁.act τ) := rfl

theorem symplectic_action_structure.act_preserves_property {M : ℕ} (Γ : symplectic_action_structure g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) : symmetric_positive_definite_imag (Γ.act τ) := by
  rw [Γ.extend_agrees_on_subring τ hτ]
  exact symplectic_action_preserves_siegel_upper_half_space Γ.h_symplectic_2 hτ

theorem symmetric_positive_definite_imag.matrix_property_zero_zero_nonzero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : symmetric_positive_definite_imag τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos : 0 < (τ.map Complex.im) 0 0 := hτ.2.diag_pos
  simp [h] at hpos

theorem exists_symplectic_adds_to_zero_zero {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : symplectic_action_structure (g + 1) M, ∀ τ, symmetric_positive_definite_imag τ → Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨Θ, hΘ⟩ := exists_group_action_shift_by_integer (g := g) hM h4 k
  exact ⟨{ Θ with
    matrix := block_matrix_with_k g k
    h_symplectic_2 := shear_matrix_is_symplectic k
    extend_agrees_on_subring := fun τ _ => by rw [hΘ, shear_matrix_action_on_tau] }, fun τ _ => hΘ τ⟩

theorem exists_symplectic_conjugation_by_unit {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {U : Matrix (Fin g) (Fin g) ℤ}
    (hU : IsUnit U.det) :
    ∃ Γ : symplectic_action_structure g M, ∀ τ, symmetric_positive_definite_imag τ → Γ.act τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ)) := by
  obtain ⟨Θ, hΘ⟩ := unit_det_conjugation_action hM h4 hU
  exact ⟨{ Θ with
    matrix := symplectic_block_matrix_gaussian_theta_transformations_3 U
    h_symplectic_2 := block_matrix_is_symplectic_gaussian_theta_transformations hU
    extend_agrees_on_subring := fun τ _ => by rw [hΘ, block_symplectic_action_on_tau hU] }, fun τ _ => hΘ τ⟩

theorem exists_symplectic_preserves_imaginary_det {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : symplectic_action_structure (g + 1) M, ∀ τ, symmetric_positive_definite_imag τ → Γ.act τ = matrix_invert_step τ ∧
      ((Γ.act τ).map Complex.im).det * ‖τ 0 0‖ ^ 2 = (τ.map Complex.im).det := by
  obtain ⟨Θ, hΘ⟩ := exists_group_action_equals_map (g := g) hM h4
  refine ⟨{ Θ with
    matrix := elementary_block_matrix g
    h_symplectic_2 := specific_matrix_is_symplectic
    extend_agrees_on_subring := fun τ hτ => by rw [hΘ, specific_symplectic_action_equals hτ.matrix_property_zero_zero_nonzero] }, fun τ hτ => ?_⟩
  refine ⟨hΘ τ, ?_⟩
  have h := symplectic_transform_det_identity specific_matrix_is_symplectic hτ
  rw [specific_symplectic_action_determinant, specific_symplectic_action_equals hτ.matrix_property_zero_zero_nonzero] at h
  rw [show Θ.act τ = matrix_invert_step τ from hΘ τ]
  exact h

theorem symplectic_action_structure.symplectic_action_imaginary_det_bdd_above {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    BddAbove (Set.range fun Γ : symplectic_action_structure g M => ((Γ.act τ).map Complex.im).det) := by
  obtain ⟨κ, hκ, hle⟩ := symplectic_det_uniform_lower_bound hτ
  refine ⟨(τ.map Complex.im).det / κ ^ 2, ?_⟩
  rintro _ ⟨Γ, rfl⟩
  show ((Γ.act τ).map Complex.im).det ≤ _
  have hd := hle Γ.matrix Γ.h_symplectic_2
  have hpos : 0 < ‖(matrix_lower_left_times_tau_plus_lower_right Γ.matrix τ).det‖ ^ 2 := pow_pos (hκ.trans_le hd) 2
  have h := symplectic_transform_det_identity Γ.h_symplectic_2 hτ
  rw [← Γ.extend_agrees_on_subring τ hτ] at h
  rw [eq_div_of_mul_eq hpos.ne' h]
  exact div_le_div_of_nonneg_left hτ.2.det_pos.le (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le hd 2)

end bounded_height_framework.gaussian_theta_transformations
