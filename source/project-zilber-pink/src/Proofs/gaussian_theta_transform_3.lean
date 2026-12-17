module
public import Proofs.cyclotomic_twisted_eval
public import Proofs.symplectic_congruence_level

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

def theta_transformation_property_gaussian_theta_transformations_2 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ → ∃ ε : shift_pair g M → ℂ,
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧
        ∀ τ, symmetric_positive_definite_imag τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

theorem main_conclusion_gaussian_theta_transformations_2 (hB : theta_modular_transformation_gaussian_theta_transformations_3)
    (hE : theta_equivalence_periodic) (h_inj_result : existence_differentiable_theta_correspondence) (h_applied_result : continuous_theta_map_quasi_periodicity)
    (h_periodic_affine : periodic_differentiable_is_affine) (hInj : theta_proportional_implies_lattice_shift) (left_kernel_of_one_minus_eps : affine_theta_implies_symplectic)
    (hT : theta_transformation_property_gaussian_theta_transformations_2) (hC : theta_constant_nonvanishing_reduction) :
    existence_of_zprime_for_related_matrices := by
  intro g
  obtain ⟨K, hK, strong_kernel_prop⟩ := symplectic_reduction_modular_existence hB hE h_inj_result h_applied_result h_periodic_affine hInj left_kernel_of_one_minus_eps g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM eval_homogeneous_division_equivalence τ₁ τ₂ h₁ h₂ log_height_div z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := strong_kernel_prop M hM (dvd_trans ⟨K₂, rfl⟩ eval_homogeneous_division_equivalence) τ₁ τ₂ h₁ h₂ log_height_div
  have two_dvd_m : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ eval_homogeneous_division_equivalence
  obtain ⟨ε, h_epsilon_bound_2, h_epsilon⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ eval_homogeneous_division_equivalence) two_dvd_m γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_epsilon τ₁ h₁
  obtain ⟨κ, hκ, h_kappa_2⟩ := log_height_div
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_c_prime_2, kernel_nonzero⟩ := hC g 2 M τ₁ c le_rfl hM two_dvd_m h₁
    have e₁ := congrFun h_kappa_2 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [theta_series_zero_linear_term, Pi.smul_apply, smul_eq_mul] at e₁ kernel_nonzero
    rw [h_epsilon_bound_2 c c' h_c_prime_2]
    apply mul_right_cancel₀ kernel_nonzero
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end bounded_height_framework.gaussian_theta_transformations
