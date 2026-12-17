module
public import Proofs.mahler_measure_lattice_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix height_discriminant_degree_bounds

private theorem matrix_op_one_is_identity {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have hd_one_one : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have blocks_eq : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, hd_one_one, h12, h21, blocks_eq]

private theorem symplectic_inverse_mul_eq_one {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
  congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem alias_divisibility_from_frame_bound : divisibility_from_frame_bound := by
  intro c M₁ hact h_main_bound_3 det_ratio_eq pred_trace g
  obtain ⟨hc, hτ⟩ := h_main_bound_3 g
  refine ⟨by positivity, ?_⟩
  intro M hM hdvd τ h_tendsto_11
  simp only at hdvd
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ g (c g) ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left (M₁ g (c g)) 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ h_tendsto_11
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ h_tendsto_11
  obtain ⟨f, hf⟩ := det_ratio_eq g (c g) hc M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have h_valuation_filtration := pred_trace g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', symplectic_inverse_mul_eq_one, matrix_op_one_is_identity] at h_valuation_filtration

end bounded_height_framework_2.gaussian_theta_transformations
