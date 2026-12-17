module

public import Proofs.theta_transformation_law_3
import Proofs.symplectic_theta_multiplier

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma congruence_level_reduction {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n 4 γ) : congruent_identity_mod_n 2 γ := fun i j =>
  dvd_trans ⟨2, by norm_num⟩ (h i j)

private lemma theta_multiplier_squared_equals_determinant (hC : level_two_theta_multiplier) (hV : level_four_symplectic_theta_existence)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (h4 : congruent_identity_mod_n 4 γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {s : ℂ}
    (hs : theta_transformation_property_gaussian_theta_transformations_3 γ τ s) : s ^ 2 = (denominator_block γ τ).det := by
  obtain ⟨c, hc⟩ := hC g γ hγ (congruence_level_reduction h4)
  obtain ⟨τ₀, h_tau0_nonneg, s₀, hs₀, h_period_domain⟩ := hV g γ hγ h4
  have det_bound_divisibility : (denominator_block γ τ₀).det ≠ 0 :=
    (symplectic_action_well_definedness_instance g γ hγ τ₀ h_tau0_nonneg).1.ne_zero
  have hc₀ := hc τ₀ h_tau0_nonneg s₀ hs₀
  rw [h_period_domain] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (denominator_block γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right det_bound_divisibility)
  rw [hc τ hτ s hs, hc1, one_mul]

theorem theta_constant_identity_from_level_two_and_four : implication_chain_theta_identity := by
  intro hC hV g γ hγ h4 τ hτ z
  obtain ⟨s, -, hs⟩ := symplectic_mod2_nonzero_theta_solution hγ (congruence_level_reduction h4) hτ
  have hsq := theta_multiplier_squared_equals_determinant hC hV hγ h4 hτ hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (denominator_block γ τ)⁻¹ᵀ) *ᵥ z
  have hθ : theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ τ) 0 0 ((denominator_block γ τ)⁻¹ᵀ *ᵥ z) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z * Complex.exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have exp_nilpotent_intertiner : Complex.exp (2 * Real.pi * I * q) = Complex.exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, exp_nilpotent_intertiner]
  ring

end bounded_height_framework_2.gaussian_theta_transformations
