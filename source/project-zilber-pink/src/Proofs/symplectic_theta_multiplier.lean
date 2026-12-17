module
public import Proofs.theta_multiplier_properties
public import Proofs.gaussian_theta_shift
public import Proofs.symplectic_block_relations
public import Proofs.torus_projection_lift
public import Proofs.gaussian_theta_summability_4

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma cast_div_two_eq_half_cast {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = int_to_complex_embedding_gaussian_theta_transformations_2 (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [int_to_complex_embedding_gaussian_theta_transformations_2, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma quadratic_form_even_shift_invariant (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : theta_series_sum_gaussian_theta_transformations_2 τ (int_to_complex_embedding_gaussian_theta_transformations_2 u) (int_to_complex_embedding_gaussian_theta_transformations_2 v) z = theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z := by
  have h1 := theta_shift_invariance_first τ 0 (int_to_complex_embedding_gaussian_theta_transformations_2 v) z u
  have h2 := theta_shift_second_characteristic τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma symplectic_lower_left_div_two {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma symplectic_upper_right_div_two {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma congruence_id_mod_product_implies_mod_factor {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : congruent_identity_mod_n (n * m) γ) : congruent_identity_mod_n m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem symplectic_mod2_nonzero_theta_solution {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : congruent_identity_mod_n 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) : ∃ s : ℂ, s ≠ 0 ∧ theta_transformation_property_gaussian_theta_transformations_3 γ τ s := by
  obtain ⟨s, hs0, hs⟩ := theta_functional_equation_nonzero symplectic_action_well_definedness_instance
    theta_span_submodule_main nonvanishing_of_period_matrix_gaussian_theta_transformations_3 hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (symplectic_lower_left_div_two h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (symplectic_upper_right_div_two h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      int_to_complex_embedding_gaussian_theta_transformations_2 (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := cast_div_two_eq_half_cast hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      int_to_complex_embedding_gaussian_theta_transformations_2 (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := cast_div_two_eq_half_cast hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, quadratic_form_even_shift_invariant] at hz
  exact hz

theorem uniform_bounded_theta_multiplier_implication (hF : uniform_bounded_theta_multiplier) :
    symplectic_theta_transformation_property := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : congruent_identity_mod_n K γ := congruence_id_mod_product_implies_mod_factor hcong
  have h2 : congruent_identity_mod_n 2 γ := congruence_id_mod_product_implies_mod_factor (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := symplectic_mod2_nonzero_theta_solution hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (denominator_block γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : theta_series_sum_gaussian_theta_transformations_2 (numerator_block γ τ) 0 0 ((denominator_block γ τ)⁻¹ᵀ *ᵥ z) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have exp_nilpotent_intertiner : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, exp_nilpotent_intertiner]
  ring

theorem implication_chain_theta_main : implication_chain_theta := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : congruent_identity_mod_n K γ := congruence_id_mod_product_implies_mod_factor hcong
  have h2 : congruent_identity_mod_n 2 γ := congruence_id_mod_product_implies_mod_factor (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, h_tau0_nonneg, s₀, hs₀, h_period_domain⟩ := hV' γ hγ hK'
  have differentiability_of_matrix_determinant : (denominator_block γ τ₀).det ≠ 0 :=
    (symplectic_action_well_definedness_instance g γ hγ τ₀ h_tau0_nonneg).1.ne_zero
  have hc₀ := hc τ₀ h_tau0_nonneg s₀ hs₀
  rw [h_period_domain] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (denominator_block γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right differentiability_of_matrix_determinant)
  rw [hc τ hτ s hs, hc1, one_mul]

end bounded_height_framework.gaussian_theta_transformations

