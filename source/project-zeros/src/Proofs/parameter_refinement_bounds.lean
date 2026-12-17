module

public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.admissible_witness_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.parameter_refinement_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem power_inequality_b_u_m_k {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (main_conjunction_third_group_holds : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu main_conjunction_third_group_holds

theorem monotonicity_in_zeta {ω : prime_weight_structure} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.frame_prop_condition Y ζ) (hζ : ζ ≤ ζ') : ω.frame_prop_condition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem lo_bounded_by_Y (sc : sieve_parameter_context) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2

theorem sqrt_exp_bound {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem existence_of_refined_parameters (hS : uniform_nonempty_property) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : sieve_parameter_context, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ main_hypothesis_bundle_main_sieve_estimate cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.field_sieve_data sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := existence_of_bound_c_for hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have pow_le_house_pow : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have ncf_bound : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_c_sq_bound : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_card_mul_le : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_nlinarith_bound : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have norm_inv_two_complex_le_one : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR h_continuous_on_2 => ?_⟩
  obtain ⟨⟨he, term_dkpmwk⟩, hK, k_eta_bound_2, h_bound_122, hlo, hΛ, hfl, volume_real_thin_eq, h_bound_plus_kappa⟩ := hR
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_lo_bounded := lo_bounded_by_Y sc
  have linear_bound : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans h_lo_bounded
  have h_r_bound_le_qy : 1 ≤ sc.Y := (one_le_pow₀ h_product_ge_one).trans linear_bound
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_strict_witness : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos log_height_nonneg _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.log_bound_34
  have tau_im_bound : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ h_r_bound_le_qy (by have := sc.n_at_least_one; omega)).trans h_strict_witness
  have h_t_le_pow_4 : sc.T ≤ sc.T ^ N := le_self_pow₀ analytic_approx (by omega)
  have h_pow_le_pow_50 : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ analytic_approx pow_le_house_pow
  have h_continuous_3 : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta) _
  have power_le_growth : sc.T ^ N ≤ sc.G := h_pow_le_pow_50.trans (h_continuous_3.trans h_continuous_on_2)
  have pow_positive : 0 < sc.T ^ N := pow_pos valuation_subring_integral N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos pow_positive cF)
  have h_inv_tn_le : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ pow_positive (le_self_pow₀ (one_le_pow₀ analytic_approx) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hcM)
  have h_ramification_tower : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx ncf_bound)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) h_ramification_tower 4)
  have h_lambda_nonneg_2 : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
    refine le_trans ?_ sc.scale_bound
    exact pow_le_pow_left₀ (div_nonneg h_min_spec he0.le) (div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive hee) 20
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_34 := sc.log_bound_34.trans h_t_le_pow_4,
      sc_T_lower_bound := sc.sc_T_lower_bound.trans h_t_le_pow_4, t_upper_bound := power_le_growth, chain_edge_lengths_positive := he0, linear_log_cubic_bound := h_inv_tn_le, tau_positive_2 := sc.tau_positive_2,
      tau_le_bound_2 := hτ', scale_bound := h_lambda_nonneg_2 }
  have iterated_tower_bounds_2 : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have t_le_pow_bound : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ analytic_approx (by omega)
  have h_bound_for_k_2 : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.frame_prop_condition ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine monotonicity_in_zeta volume_real_thin_eq (inv_anti₀ (pow_pos (pow_pos valuation_subring_integral _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ analytic_approx hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, term_dkpmwk⟩, hK.trans h_t_le_pow_4, k_eta_bound_2.trans h_t_le_pow_4, ?_, ?_, ?_, hfl, ?_, h_bound_plus_kappa⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [iterated_tower_bounds_2]
      exact (pow_le_pow_right₀ analytic_approx hcM).trans h_bound_122
    · exact (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hN1 hcM).trans hlo
    · exact (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hN1 hcM).trans hΛ
    · show sc.ω.frame_prop_condition ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [iterated_tower_bounds_2, ← pow_one (sc.T ^ (N * cF))]
      exact h_bound_for_k_2 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have h_x_le_shift : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hN1 h_c_sq_bound).trans linear_bound
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) h_x_le_shift _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ h_r_bound_le_qy (by have := sc.n_at_least_one; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) h_strict_witness 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul h_strict_witness hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have h_norm_sq : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) analytic_approx) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ h_product_ge_one norm_inv_two_complex_le_one
        _ ≤ Real.exp sc.T := linear_bound.trans tau_im_bound
    have h_beta_prop := sqrt_exp_bound (by linarith) h_norm_sq
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.sc_T_lower_bound]
    have h_e_eq_zero : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 h_beta_prop (by linarith) h_e_eq_zero) le_rfl h_e_eq_zero (mul_nonneg h_e_eq_zero h_e_eq_zero)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst bound_second hle hq_bound h_log_bound_24
    have hW : integral_section_main cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans t_le_pow_bound, k_eta_bound_2.trans t_le_pow_bound, ?_, ?_, ?_, hfl, ?_, h_bound_plus_kappa⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ analytic_approx h_card_mul_le).trans h_bound_122
      · exact (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hM1 h_card_mul_le).trans hlo
      · exact (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hM1 h_card_mul_le).trans hΛ
      · exact h_bound_for_k_2 cH h_card_mul_le
    have h_aeval_in_p : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hM1 h_card_mul_le).trans h_continuous_on_2
    have h_tau_map : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have h_ratio_nonneg_3 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
      have e_over_t_le_one : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
      have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; exact analytic_approx)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
        _ ≤ sc.e / sc.T := pow_le_of_le_one h_ratio_nonneg_3 (e_over_t_le_one.trans he1) (by norm_num)
        _ ≤ sc.e := e_over_t_le_one
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx h_card_mul_le)
    have height_product_bound_height_invariance_and_dependence : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (power_inequality_b_u_m_k one_le_exp_beta analytic_approx hM1 h_nlinarith_bound).trans (linear_bound.trans tau_im_bound)
      have hx := sqrt_exp_bound (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul h_strict_witness hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := hq_bound
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine h_log_bound_24.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.sc_T_lower_bound]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ analytic_approx hN
    have h_indep_family_2 : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ analytic_approx hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [iterated_tower_bounds_2]
    exact hH w sc' g (sc.T ^ (N * cF)) h_indep_family_2 hinv hW h_aeval_in_p h_tau_map term_dkpmwk a Q₂ hst bound_second hle height_product_bound_height_invariance_and_dependence hQ

end spectral_character_approximation.jacobian_chart_compatibility_lifting.parameter_refinement_inequalities
