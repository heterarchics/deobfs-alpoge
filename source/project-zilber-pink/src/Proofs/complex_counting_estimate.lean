import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.coverable_bound_monotonicity
import Proofs.abc_approximation_bounds_3
import Proofs.complex_norm_approximation_bounds
import Proofs.conditional_truncation_abc

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_counting_estimates

open Metric

theorem counting_estimate_complex {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (obtain_laurent ζ : ℂ)
    (dedekind_zeta_nonvanishing : Finset ℂ) (Z_satisfies_relation : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < scaled_length μ κ)
    (theta_kappa_eq_one : scaled_length μ κ ≤ 1 / 16) (hr : 0 < r) (h_r_le_r_pow4 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (rank_bound_on_ball : ∀ a α, P a α → ∀ z ∈ ball obtain_laurent (scaled_length μ κ * ρ), rank_bound_inequality μ κ ρ (fun z => c a z α) z)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a α, ¬ P a α → ∀ z ∈ ball obtain_laurent (3 * ρ), c a z α = 0)
    (h_exists_alpha : ∀ a, ∃ α, P a α)
    (h_finite_zero_set_2 : ∀ a α z, P a α → z ∈ ball obtain_laurent (scaled_length μ κ * ρ) → c a z α = 0 → z ∈ dedekind_zeta_nonvanishing)
    (h_min_image_4 : ∀ u, ∀ z ∈ dedekind_zeta_nonvanishing, ‖u - Z_satisfies_relation u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball obtain_laurent (scaled_length μ κ * ρ / 2) ∧ Z_satisfies_relation u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < scaled_length μ κ * ρ / 2) :
    auxiliary_structure_for_height_bound c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have h_sigma_exists_2 := sig_pos μ
  have hσ2 := sig_at_most_half μ
  set θ := scaled_length μ κ with h_theta_def
  have ideal_to_etale := approximation_transfer_to_covering_holds ι J c c U ζ h (sig μ) r η hh h_sigma_exists_2 hr hη.le ?_ ?_ ?_
  · refine subset_monotone_bound c r η ideal_to_etale le_rfl ?_
    have r_sig_le_one : r * sig μ ≤ 1 := by nlinarith
    have r_sig_mu_pos : 0 < r * sig μ := mul_pos hr h_sigma_exists_2
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ r_sig_mu_pos]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, norm_sq_eq_4, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, norm_sq_eq_4, height_bound_with_discriminant_height_and_lattice_definitions, -, hd⟩ := hU u0 hu0
    have h_total_coeff_2 : sig μ * h ≤ h := by nlinarith
    have ball_subset_2 : ball u0 h ⊆ ball obtain_laurent (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 obtain_laurent
      linarith
    have h_ball_subset_3 : ball obtain_laurent (θ * ρ) ⊆ ball obtain_laurent (3 * ρ) := ball_subset_ball (by nlinarith)
    have ball_membership_2 : u0 ∈ ball obtain_laurent (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have h_nonzero_in_ball : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have h_z_eq := h_finite_zero_set_2 a α z hP (ball_subset_2 hz) h0
      have h1 := h_min_image_4 u0 z h_z_eq
      rw [norm_sq_eq_4] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (rank_bound_on_ball a α hP u0 ball_membership_2).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact house_zero_eq_zero_house_function_and_theta_polynomials a α hP z (h_ball_subset_3 (ball_subset_2 (ball_subset_ball h_total_coeff_2 hz)))
    · obtain ⟨α, hP⟩ := h_exists_alpha a
      exact fun h0 => h_nonzero_in_ball α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (main_module_assembly μ κ ρ (fun z => c a z α) u0 h hρ (rank_bound_on_ball a α hP u0 ball_membership_2) hh
          (by nlinarith) (h_nonzero_in_ball α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [house_zero_eq_zero_house_function_and_theta_polynomials a α hP z (h_ball_subset_3 (ball_subset_2 (ball_subset_ball h_total_coeff_2 hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end abc_analytic_foundation.A.abc_counting_estimates
