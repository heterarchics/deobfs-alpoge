module
public import Proofs.gaussian_theta_transitivity

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

theorem implies_gaussian_theta_transformations_5 : main_theorem_six_symplectic_theta := by
  intro strong_kernel_prop hT hC g
  obtain ⟨K, hK, strong_kernel_prop⟩ := strong_kernel_prop g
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
    obtain ⟨c', h_c_prime_2, kernel_nonzero⟩ := hC g M τ₁ c hM two_dvd_m h₁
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
