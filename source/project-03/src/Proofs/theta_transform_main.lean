module
public import Proofs.symplectic_theta_identity
import Proofs.theta_function_summability
import Proofs.gaussian_summability_theta_3
import Proofs.gaussian_theta_summability_4
import Proofs.symplectic_block_relations

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex Filter Topology

private lemma zero_index_shift_identity {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    theta_series_with_shift_gaussian_theta_transformations_3 M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M) =
      theta_series_sum_gaussian_theta_transformations_2 σ 0 0 z := by
  rw [theta_sum_decomposition_gaussian_theta_transformations]
  have h0 : rational_embedding_gaussian_theta_transformations M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [rational_embedding_gaussian_theta_transformations]
  simp only [h0]

theorem main_result_under_hypotheses_gaussian_theta_transformations_2 (hL : theta_transformation_uniqueness)
    (hS : symplectic_theta_transformation_property) : theta_transformation_determinant := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM log_height_division_bound γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ log_height_division_bound) γ hγ hcong τ hτ A h hθ
  have h_congruent_mod_n : congruent_identity_mod_n K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ log_height_division_bound)) (hcong i j)
  have two_dvd_m : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ log_height_division_bound
  have hsq := hS' γ hγ h_congruent_mod_n τ hτ
  have hτ' : symmetric_positive_definite_imag (numerator_block γ τ) := (symplectic_action_well_definedness_instance g γ hγ τ hτ).2.1
  set P := (denominator_block γ τ)⁻¹ᵀ with hP
  set d := (denominator_block γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : derivation_rank_kernel_structure g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have drop_first_var_aeval : ∀ z, (h z ^ 2 - d * E z) * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, zero_index_shift_identity, zero_index_shift_identity] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := theta_function_nonvanishing_gaussian_theta_transformations g M two_dvd_m hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c₁ ^ 2 with hΦ
  have h_phi_times_theta_sq : ∀ z, Φ z * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination theta_series_with_shift_gaussian_theta_transformations_3 M τ z c₁ ^ 2 * drop_first_var_aeval z
  have forall_degree_cond : Continuous Φ := by
    have h1 : Continuous fun w => theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) w c₁ :=
      continuousOn_univ.mp (theta_function_analytic_on_univ g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w c₁ :=
      continuousOn_univ.mp (theta_function_analytic_on_univ g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have delta_neighborhood : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z ≠ 0 := by
    by_contra kernel_nonzero
    rw [Filter.not_frequently] at kernel_nonzero
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c₀) =ᶠ[𝓝 0] 0 :=
      kernel_nonzero.mono fun z hz => by simpa [hc₀, zero_index_shift_identity] using hz
    have house_zero_eq_zero_house_function_and_theta_polynomials := (theta_function_analytic_on_univ g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨z, hz⟩ := nonvanishing_of_period_matrix_gaussian_theta_transformations_3 g M τ hτ c₀
    exact hz (house_zero_eq_zero_house_function_and_theta_polynomials (Set.mem_univ z))
  have phi_zero : Φ 0 = 0 := by
    by_contra kernel_nonzero
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := forall_degree_cond.continuousAt.eventually_ne kernel_nonzero
    obtain ⟨z, hz₁, hz₂⟩ := (delta_neighborhood.and_eventually homogeneous_form_eval_diophantine_approximation_main_2).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (h_phi_times_theta_sq z)
  have h_e_eq_zero : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, h_e_eq_zero, mulVec_zero, mul_one] at phi_zero
  have tag_minus_scaled_lt_c : theta_series_with_shift_gaussian_theta_transformations_3 M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * theta_series_with_shift_gaussian_theta_transformations_3 M τ 0 c₁ ^ 2 = 0 := by
    linear_combination phi_zero -
      (theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) 0 c₁ + h 0 * theta_series_with_shift_gaussian_theta_transformations_3 M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') tag_minus_scaled_lt_c

end bounded_height_framework.gaussian_theta_transformations

