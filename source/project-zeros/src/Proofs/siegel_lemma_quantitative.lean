module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.spectral_frame_parameters
public import Proofs.geometric_grid_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_existence_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem siegel_lemma_quantitative : ∀ c' : ℕ, ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50), 1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M →
    100 ≤ z → z ≤ witt_vector_root_data → sc.n * Real.log sc.Y ≤ z → spectral_character_approximation.approx_condition_D c' sc (spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x witt_vector_root_data Θ sc h η M z hh hη eta_bound hx st hz h_sqrt_le_theta_2 hnz
  have hcc : c' ≤ c' + 1 := by omega
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) st.step.pow_le
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans st.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (subexponential_matrix.log_threshold_exponent η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_log_bound_68 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_nonneg_3 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_log_threshold_nonneg : (0 : ℤ) ≤ subexponential_matrix.log_threshold_exponent η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_log_bound_68.le hη.le)
  have main_result_component : ((g.K : ℕ) : ℤ) = subexponential_matrix.log_threshold_exponent η := by
    show (((subexponential_matrix.log_threshold_exponent η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_log_threshold_nonneg, sub_zero]
  have k_div_r_nonneg : (g.K : ℝ) = ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, main_result_component]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [k_div_r_nonneg]
    exact (Int.ceil_lt_add_one _).le
  have k_eta_bound_2 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_k_leq_theta : (g.K : ℝ) ≤ Θ := by
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_log_nonneg_3 hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have h_exp_bound_10 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have h_log_bound_96 : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 k_eta_bound_2
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 eta_bound
    linarith
  have h_inv_weight_continuous : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcc)
  have sieve_card_bound : main_hypothesis_bundle_main_sieve_estimate c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_k_leq_theta.trans h_scaled_bound_le_threshold, h_log_bound_96.trans (by linarith [sc.sc_T_lower_bound]), ?_, ?_, ?_, st.transcendental_adjoin_dedekind_finite.lo_is_nat_floor,
      fun P hP => ⟨(st.transcendental_adjoin_dedekind_finite.thin P hP).1, (st.transcendental_adjoin_dedekind_finite.thin P hP).2.trans ?_⟩, st.transcendental_adjoin_dedekind_finite.Y_sandwich_bound⟩
    · rw [st.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
    · rw [hβ]
      exact st.transcendental_adjoin_dedekind_finite.h_inv_le_tau
    · rw [hβ]
      exact (pow_le_pow_right₀ analytic_approx hcc).trans st.transcendental_adjoin_dedekind_finite.t_pow_le_h
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_t hcc).trans st.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_t hcc).trans st.transcendental_adjoin_dedekind_finite.scale_bound
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra kernel_nonzero_2
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
      have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [kernel_nonzero_2, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
      exact le_trans h1 (sc.scaled_component_has P hP).2
    have h_ratio_bound_6 : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have h_log_y_eq : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨sieve_card_bound, hz, h_sqrt_le_theta_2.trans st.w_le_theta, (pow_le_pow_right₀ h_defect_lower_bound hcc).trans st.step.pow_le, hn, hnz, h_k_leq_theta, h_log_bound_96,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have norm_nonneg_z : (0 : ℝ) < z := by linarith
    have h1 : witt_vector_root_data ^ (-((3 : ℕ) : ℝ)) = (witt_vector_root_data ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.h_lower_bound_31]), Real.rpow_natCast]
    have h2 := st.eta_bound_7
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos norm_nonneg_z 3) (pow_le_pow_left₀ norm_nonneg_z.le h_sqrt_le_theta_2 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ h_mem_t hcc).trans st.transcendental_adjoin_dedekind_finite.threshold_bound_5

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_existence_results
