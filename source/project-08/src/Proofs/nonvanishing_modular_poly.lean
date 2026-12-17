module
public import Proofs.j_invariant_polynomial_expansion
public import Proofs.taylor_series_algebra_ops
public import Proofs.q_function_asymptotics
public import Proofs.analytic_conjugation
public import Proofs.modular_discriminant_analytic_2
public import Proofs.schwarzian_mobius_j_invariant

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology

public theorem main_result_nonvanishing_over_complex : nonvanishing_over_complex := by
  intro p j₀ u φ A hp h5 hu hφ hA total_coeff_degree house_zero_eq_zero_house_function_and_theta_polynomials
  have sieve_bound : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨_, _, _, h | h⟩ := hu
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := hu
    · have h4 : ((a : ℂ) + b * θ) ^ 4 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : ℂ) = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b * θ) * h1 + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
    · have reduction_coordinate_height_dichotomy : ((a : ℂ) + b * θ) ^ 6 = 0 := by rw [← hu]; ring
      have h1 : (a : ℂ) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp reduction_coordinate_height_dichotomy
      have hp0 : (p : ℂ) = 0 := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ)      = p := by exact_mod_cast hab
        rw [← this]; push_cast
        linear_combination (↑a - ↑b - ↑b * θ) * h1    + (b : ℂ) ^ 2 * hθ
      exact hp.ne_zero (by exact_mod_cast hp0)
  obtain ⟨g, R, τ₀, ζ, e, a, b, c, d, he, hζ, h_tau0_nonneg, det_bound_divisibility, hg, hg0, hg1, hR, r_nonneg, omega1_relation, h_mul_vec_zero, h_g_le_n_3,
    h_intro_23, h_partition_prop⟩ := main_construction_theorem_valuation_height_bounds_5 hp hu
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have : moebius_transform a b c d τ₀ = 0 := by simp [moebius_transform, h]
    rw [omega1_relation] at this
    simp [this] at h_tau0_nonneg
  have h_analytic_at_5 : AnalyticAt ℂ (moebius_transform a b c d) τ₀ := by
    unfold moebius_transform
    fun_prop (disch := exact hcd)
  obtain ⟨ψ, hψ, psi_zero_eq, h_cont_diff_local_inverse, h_indep_snd⟩ :=
    analytic_conjugation_factorization he hζ hg hg0 hg1 hR r_nonneg h_analytic_at_5 omega1_relation h_g_le_n_3 h_intro_23
  rw [h_mul_vec_zero] at h_cont_diff_local_inverse
  have h_moebius_tendsto : Tendsto (moebius_transform a b c d) (𝓝 τ₀) (𝓝 τ₀) := by
    simpa [omega1_relation] using h_analytic_at_5.continuousAt.tendsto
  have hrel : ∀ᶠ τ in 𝓝 τ₀,
      j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ) = j₀ + ψ (j_invariant_valuation_height_bounds_5 τ - j₀) := by
    filter_upwards [h_partition_prop, h_moebius_tendsto.eventually h_partition_prop, h_indep_snd] with τ h1 h2 h3
    rw [h2, h1, add_sub_cancel_left, ← h3]
  have j_invariant_ratio_eq : j_invariant_valuation_height_bounds_5 τ₀ = j₀ := by
    rw [h_partition_prop.self_of_nhds, hg0, zero_pow he.ne', add_zero]
  have hnc : ∀ᶠ τ in 𝓝[≠] τ₀, j_invariant_valuation_height_bounds_5 τ ≠ j₀ := by
    filter_upwards [hg.differentiableAt.hasDerivAt.eventually_ne hg1,
      nhdsWithin_le_nhds h_partition_prop] with τ h1 h2
    rw [h2, hg0] at *
    intro h
    exact h1 (pow_eq_zero_iff he.ne' |>.mp (by simpa using h))
  have hpos : 0 < a * d - b * c := by rw [det_bound_divisibility]; exact_mod_cast hp.pos
  have h_basis_3 := j_invariant_analytic_vanishing h_tau0_nonneg hpos j_invariant_ratio_eq hψ hrel hnc
  have h_intro_b := j_invariant_derivative_taylor_condition hψ psi_zero_eq h_cont_diff_local_inverse h_basis_3
  obtain rfl := formal_group_uniqueness sieve_bound hu0 hφ h_intro_b
  have homogeneous_form_eval_diophantine_approximation_main_2 := vanishing_of_polynomial_from_taylor_series_zero hψ house_zero_eq_zero_house_function_and_theta_polynomials
  have h_continuous_at : ContinuousAt j_invariant_valuation_height_bounds_5 τ₀ := by
    have : ContinuousAt (fun τ ↦ (j₀ : ℂ) + g τ ^ e) τ₀ :=
      continuousAt_const.add (hg.continuousAt.pow e)
    exact this.congr (h_partition_prop.mono fun τ h ↦ h.symm)
  have j_invariant_tendsto : Tendsto (fun τ ↦ j_invariant_valuation_height_bounds_5 τ - j₀) (𝓝 τ₀) (𝓝 0) := by
    have := h_continuous_at.tendsto.sub_const (j₀ : ℂ)
    rwa [j_invariant_ratio_eq, sub_self] at this
  have h_homogeneous_in_set : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A = 0 := by
    filter_upwards [j_invariant_tendsto.eventually homogeneous_form_eval_diophantine_approximation_main_2, hrel] with τ h1 h2
    rw [h2]
    simpa using h1
  exact hA (modular_poly_vanishes_identically hp det_bound_divisibility total_coeff_degree h_tau0_nonneg h_homogeneous_in_set)

end valuation_height_bounds_4
