import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.analytic_order_zeros
import Proofs.analytic_factorization
import Proofs.log_derivative_bound
import Proofs.log_derivative_factorization

namespace invariant_function_structure
namespace Core
namespace zero_factorization_log_deriv

open Complex Filter Topology Metric

theorem log_deriv_zero_approximation (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : growth_bound_exp_one_half_power F) (s : ℂ)
    (hs : F s ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ T : Finset ℂ, (∀ ρ, ρ ∈ T ↔ F ρ = 0 ∧ ‖ρ - s‖ ≤ R) →
      ‖deriv (logDeriv F) s + ∑ ρ ∈ T, (analyticOrderNatAt F ρ : ℂ) / (s - ρ) ^ 2‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hG
  have hFs : 0 < ‖F s‖ := norm_pos_iff.mpr hs
  have c_pos : 0 < C := by
    by_contra h
    push Not at h
    have h1 := hC s
    have h2 : C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |Real.log ‖F s‖| + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 64 * (D + 6 * C) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 1 (max ‖s‖ (A / ε)) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ le_max_left _ _
  have hms : ‖s‖ ≤ m := hm ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have monomial_in_a : A / ε ≤ m := hm ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨m ^ 2, fun R hR T hT => ?_⟩
  have r_nonneg : 0 ≤ R := le_trans (by positivity) hR
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt R := ⟨_, rfl⟩
  have h_u_in_r : u ^ 2 = R := by rw [hu]; exact Real.sq_sqrt r_nonneg
  have h_mu_bound_2 : m ≤ u := by rw [hu]; exact (Real.le_sqrt (by linarith) r_nonneg).mpr hR
  have hu1 : 1 ≤ u := le_trans hm1 h_mu_bound_2
  have hu0 : 0 ≤ u := le_trans zero_le_one hu1
  have hR1 : 1 ≤ R := by rw [← h_u_in_r]; nlinarith
  have h_r_nonneg : 0 < R := by linarith
  have h_rs_bound : ‖s‖ ≤ R := by rw [← h_u_in_r]; nlinarith
  obtain ⟨g, hg, hfac, hg0⟩ := finite_zero_factorization F hF s hs T (fun ρ hρ => ((hT ρ).1 hρ).1)
  have v_le_bound_expr := log_deriv_factorization_correction F g hF hg T (analyticOrderNatAt F) hfac s hs
  rw [← v_le_bound_expr]
  have hgne : ∀ z ∈ ball s R, g z ≠ 0 := by
    intro z hz h0
    obtain ⟨h1, h2⟩ := hg0 z h0
    rw [mem_ball, dist_eq_norm] at hz
    exact h2 ((hT z).2 ⟨h1, hz.le⟩)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ∑ ρ ∈ T, analyticOrderNatAt F ρ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * (3 * R) ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have h_integrally_closed : 0 < R ^ n := pow_pos h_r_nonneg n
  have h_deriv_bound_3 : ∀ w ∈ frontier (ball s (2 * R)), ‖g w‖ ≤ C * Real.exp K / R ^ n := by
    intro w hw
    rw [frontier_ball s (by positivity : (2 * R) ≠ 0), mem_sphere, dist_eq_norm] at hw
    have hP : R ^ n ≤ ‖∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt F ρ‖ := by
      rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod₀
      · intro ρ _
        positivity
      · intro ρ hρ
        rw [norm_pow]
        apply pow_le_pow_left₀ h_r_nonneg.le
        have h1 := ((hT ρ).1 hρ).2
        have h2 : ‖w - s‖ ≤ ‖w - ρ‖ + ‖ρ - s‖ := by
          calc ‖w - s‖ = ‖(w - ρ) + (ρ - s)‖ := by rw [sub_add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        linarith
    have h_decomp_5 : ‖w‖ ≤ 3 * R := by
      have h1 : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by
        calc ‖w‖ = ‖(w - s) + s‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
    have h_nested_poly_bounded : ‖F w‖ ≤ C * Real.exp K := by
      refine le_trans (hC w) ?_
      apply mul_le_mul_of_nonneg_left _ c_pos.le
      apply Real.exp_le_exp.mpr
      rw [hK]
      apply mul_le_mul_of_nonneg_left _ c_pos.le
      exact Real.rpow_le_rpow (norm_nonneg _) h_decomp_5 (by norm_num)
    rw [le_div_iff₀ h_integrally_closed]
    calc ‖g w‖ * R ^ n ≤ ‖g w‖ * ‖∏ ρ ∈ T, (w - ρ) ^ analyticOrderNatAt F ρ‖ :=
          mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖F w‖ := by rw [hfac w, norm_mul, mul_comm]
      _ ≤ C * Real.exp K := h_nested_poly_bounded
  have hmax : ∀ z ∈ ball s R, ‖g z‖ ≤ C * Real.exp K / R ^ n := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl h_deriv_bound_3
    rw [closure_ball s (by positivity : (2 * R) ≠ 0), mem_closedBall]
    rw [mem_ball] at hz
    linarith
  have center_eq_comap : ‖F s‖ ≤ R ^ n * ‖g s‖ := by
    rw [hfac s, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀
    · intro ρ _
      positivity
    · intro ρ hρ
      rw [norm_pow, norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hT ρ).1 hρ).2 _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = D + K := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact mul_nonneg c_pos.le (Real.rpow_nonneg (by linarith) _)
  have hB0 : 0 < B := by rw [hB]; linarith
  have nonvanishing_log_representation : ∀ z ∈ ball s (4 * (R / 4)), Real.log ‖g z‖ - Real.log ‖g s‖ ≤ B := by
    intro z hz
    rw [show 4 * (R / 4) = R by ring] at hz
    have h_cond : 0 < ‖g z‖ := norm_pos_iff.mpr (hgne z hz)
    have hgs : 0 < ‖g s‖ := norm_pos_iff.mpr (hgne s (mem_ball_self h_r_nonneg))
    have hE : 0 < C * Real.exp K := mul_pos c_pos (Real.exp_pos _)
    have h1 : ‖g z‖ * ‖F s‖ ≤ C * Real.exp K * ‖g s‖ := by
      calc ‖g z‖ * ‖F s‖ ≤ (C * Real.exp K / R ^ n) * (R ^ n * ‖g s‖) :=
            mul_le_mul (hmax z hz) center_eq_comap hFs.le (div_nonneg hE.le h_integrally_closed.le)
        _ = C * Real.exp K * ‖g s‖ := by field_simp
    have h2 := Real.log_le_log (mul_pos h_cond hFs) h1
    rw [Real.log_mul h_cond.ne' hFs.ne', Real.log_mul hE.ne' hgs.ne',
      Real.log_mul c_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 := le_abs_self (Real.log C)
    have h4 := neg_abs_le (Real.log ‖F s‖)
    rw [hB, hD]
    linarith
  have hfin := log_derivative_bound_zero_factorization_log_deriv g s (R / 4) B (by positivity) hB0 hg.differentiableOn
    (by rw [show 4 * (R / 4) = R by ring]; exact hgne) nonvanishing_log_representation
  refine le_trans hfin ?_
  have h_one_le_pow : (3 * R) ^ (3 / 2 : ℝ) ≤ 6 * u ^ 3 := by
    have e1 : (3 * R) ^ (3 / 2 : ℝ) = (3 * R) * Real.sqrt (3 * R) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have e2 : Real.sqrt (3 * R) = Real.sqrt 3 * u := by
      rw [Real.sqrt_mul (by norm_num), hu]
    have g_inverse_lipschitz : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    rw [e1, e2, ← h_u_in_r]
    nlinarith [mul_nonneg (pow_nonneg hu0 3) (sub_nonneg.mpr g_inverse_lipschitz)]
  have hKu : K ≤ 6 * C * u ^ 3 := by
    calc K = C * (3 * R) ^ (3 / 2 : ℝ) := hK
      _ ≤ C * (6 * u ^ 3) := mul_le_mul_of_nonneg_left h_one_le_pow c_pos.le
      _ = 6 * C * u ^ 3 := by ring
  have h_dual_deriv_2 : D ≤ D * u ^ 3 := by
    have h1 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
    nlinarith
  have h_bounded_2 : 64 * B ≤ A * u ^ 3 := by
    rw [hB, hA]
    nlinarith
  have lex_value_group : A ≤ ε * u := by
    calc A ≤ u * ε := (div_le_iff₀ hε).mp (le_trans monomial_in_a h_mu_bound_2)
      _ = ε * u := mul_comm _ _
  have h_cubic_bound_10 : A * u ^ 3 ≤ ε * u ^ 4 := by
    calc A * u ^ 3 ≤ ε * u * u ^ 3 := mul_le_mul_of_nonneg_right lex_value_group (pow_nonneg hu0 3)
      _ = ε * u ^ 4 := by ring
  have valuation_compat : ε * u ^ 4 = ε * R ^ 2 := by rw [← h_u_in_r]; ring
  rw [div_le_iff₀ (by positivity)]
  have eventually_property_c_at_top : ε * (R / 4) ^ 2 = ε * R ^ 2 / 16 := by ring
  rw [eventually_property_c_at_top]
  linarith

end zero_factorization_log_deriv
end Core
end invariant_function_structure
