module
public import Proofs.gaussian_theta_transformations_11

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

private lemma eigenvalue_ratio_from_scaled_eigenvectors {g N M : ℕ} {τ τ' : Matrix (Fin g) (Fin g) ℂ}
    {ε : derivation_rank_kernel_structure g M → ℂ} {κ lam : ℂ} (hκ : κ ≠ 0)
    (aeval_gen_zero : ∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c')
    (hnz : ∀ c, ∃ c', congruent_mod_M_over_N M N c c' ∧ theta_series_zero_linear_term M τ c' ≠ 0)
    (group_convolution_form : ∀ c, theta_series_zero_linear_term M τ' c = κ * ε c * theta_series_zero_linear_term M τ c)
    (log_height_div : theta_series_zero_linear_term M τ' = lam • theta_series_zero_linear_term M τ) (c : derivation_rank_kernel_structure g M) :
    ε c = lam / κ := by
  obtain ⟨c', h_sum_bound_16, kernel_nonzero⟩ := hnz c
  have h1 := group_convolution_form c'
  rw [log_height_div, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : lam = κ * ε c' := mul_right_cancel₀ kernel_nonzero h1
  rw [aeval_gen_zero c c' h_sum_bound_16, h2, mul_div_cancel_left₀ _ hκ]

theorem conditional_congruence_from_theta_properties : conditional_congruence := by
  intro group_convolution_form hnz g N hN
  obtain ⟨K, hK, hKM⟩ := group_convolution_form g N hN
  refine ⟨K, hK, fun M hM h_cong h_cong_result γ τ hγ hcong hτ log_height_div => ?_⟩
  obtain ⟨ε, -, aeval_gen_zero, hκ⟩ := hKM M hM h_cong h_cong_result γ hγ hcong
  obtain ⟨lam, is_homogeneous_3, h_obtain_third⟩ := log_height_div
  obtain ⟨κ, h_nonneg_expression, kappa_bound_2⟩ := hκ τ hτ
  have eigenvalue_ratio : ∀ c, ε c = lam / κ := eigenvalue_ratio_from_scaled_eigenvectors h_nonneg_expression aeval_gen_zero
    (fun c => hnz g N M τ c hN hM h_cong_result hτ) kappa_bound_2 h_obtain_third
  refine ⟨hγ, fun σ hσ => ?_⟩
  obtain ⟨h_kappa_result, h_sigma_property, h_kappa_result_2⟩ := hκ σ hσ
  refine ⟨h_kappa_result * (lam / κ), mul_ne_zero h_sigma_property (div_ne_zero is_homogeneous_3 h_nonneg_expression), ?_⟩
  funext c
  rw [h_kappa_result_2 c, eigenvalue_ratio c, Pi.smul_apply, smul_eq_mul]

end bounded_height_framework.gaussian_theta_transformations
