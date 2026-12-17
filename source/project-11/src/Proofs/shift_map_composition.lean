import Proofs.number_field_degree_bounds
import Proofs.number_field_regulator_bound
import Proofs.monic_poly_coefficient_bounds
import Proofs.theta_polynomial_weight
import Proofs.coordinate_poly_number_field
import Proofs.adic_valuation_bounds
import Proofs.witt_vector_coefficients
import Proofs.bounded_height_base

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt


theorem shift_map_composition_number_field_height_witt : bounded_height_framework.oracle_property combined_degree_bound_number_field_height_witt := by
  refine ⟨k_squared_le_combined_bound, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk quadratic_form_real_part_nonnegativity hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ left_kernel_of_one_minus_eps hz hρ hu hM h_main_2
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := number_field_integral_basis_existence F d hF
  obtain ⟨Nf, h_exists_n, h_norm_poly, nf_exists⟩ := norm_polynomial_existence hT
  have hQ : (0 : ℝ) < ((Q + 1) * combined_degree_bound_number_field_height_witt k : ℕ) := by
    have : 0 < combined_degree_bound_number_field_height_witt k := by
      unfold combined_degree_bound_number_field_height_witt cubic_degree_bound_number_field_height_witt; positivity
    positivity
  obtain ⟨ρ', w_bound_trans, h_rho_prime, h_rho_bound_2⟩ :=
    coefficient_decomposition_main hT k ρ (J / ((Q + 1) * combined_degree_bound_number_field_height_witt k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, hp_prime, hkp, h_homogeneous_in_set⟩ := main_thm_prime_existence F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk quadratic_form_real_part_nonnegativity hnk h_exists_n h_norm_poly nf_exists w_bound_trans h_rho_prime h_rho_bound_2 hC hJ₀ left_kernel_of_one_minus_eps hz hρ hu
    hM h_main_2
  have h_coeff_degree : ¬ (p : ℤ) ∣ Δ := fun h => hp_prime (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := norm_witt_vector_lift hT p h_coeff_degree
  refine ⟨p, hp, σ, fun h => hp_prime (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    main_witt_vector_conclusion hT nf_exists (fun i => (hρ i).1) h_rho_bound_2 h_coeff_degree hσ h_homogeneous_in_set⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (k_squared_le_combined_bound k) |>.trans_lt hkp

end multivariate_polynomial_homogeneous.number_field_height_witt
