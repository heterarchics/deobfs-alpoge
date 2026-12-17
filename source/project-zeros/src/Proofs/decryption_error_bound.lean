module
public import Proofs.spectral_frame_parameters
public import Proofs.height_increment_crt
import Proofs.rational_approximation_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.decryption_error

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem real_inequality_bound_log_real_inequality_bounds {T β z : ℝ} (hT : 100 ≤ T) (hβ : T ^ 35 ≤ β) (hz : 0 < z) (hypothesis_z : z ≤ T) :
    2 * 10 ^ 8 * (4 * T ^ 2) ^ 5 * Real.log ((β * T) ^ 2) ≤ β / z := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_t_le_t_pow : T ≤ T ^ 35 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 35 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_bound_122 : T ≤ β := h_t_le_t_pow.trans hβ
  have beta_ne_zero : 0 < β := by linarith
  set s := Real.sqrt β with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr beta_ne_zero
  have hss : s ^ 2 = β := Real.sq_sqrt beta_ne_zero.le
  have log_beta_bound : Real.log β = 2 * Real.log s := by
    rw [← hss, Real.log_pow]; push_cast; ring
  have h_log_card_bound_5 : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have h_log_decay_bound : Real.log (β * T) ≤ 2 * Real.log β := by
    have h1 : Real.log (β * T) ≤ Real.log (β * β) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_bound_122 beta_ne_zero.le)
    rw [Real.log_mul beta_ne_zero.ne' beta_ne_zero.ne'] at h1
    linarith
  have nonvanishing_log_representation : Real.log ((β * T) ^ 2) ≤ 8 * s := by
    rw [Real.log_pow]
    push_cast
    linarith
  have approx_element_exist : (10 : ℝ) ^ 26 ≤ T ^ 13 := by
    calc (10 : ℝ) ^ 26 = 100 ^ 13 := by norm_num
      _ ≤ T ^ 13 := pow_le_pow_left₀ (by norm_num) hT 13
  have hK : 16384 * 10 ^ 8 * T ^ 11 ≤ s := by
    have h2 : (16384 * 10 ^ 8 * T ^ 11) ^ 2 ≤ β := by
      have e : (16384 * 10 ^ 8 * T ^ 11 : ℝ) ^ 2 = 16384 ^ 2 * 10 ^ 16 * T ^ 22 := by ring
      have e2 : T ^ 35 = T ^ 13 * T ^ 22 := by ring
      have two_t_le_t_sq : 0 ≤ T ^ 22 := by positivity
      rw [e]
      nlinarith
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (by positivity)] at h3
  rw [le_div_iff₀ hz]
  have bounded_rational_projection_from_linear_map : (4 * T ^ 2) ^ 5 = 1024 * T ^ 10 := by ring
  rw [bounded_rational_projection_from_linear_map]
  have t_plus_s1_ne : 0 ≤ T ^ 10 := by positivity
  calc 2 * 10 ^ 8 * (1024 * T ^ 10) * Real.log ((β * T) ^ 2) * z
      ≤ 2 * 10 ^ 8 * (1024 * T ^ 10) * (8 * s) * T := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)) hypothesis_z hz.le (by positivity)
    _ = (16384 * 10 ^ 8 * T ^ 11) * s := by ring
    _ ≤ s * s := mul_le_mul_of_nonneg_right hK hs0.le
    _ = β := by rw [← hss]; ring

theorem main_decryption_error_bound : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ),
    approx_condition_D c sc g S z → ∀ (M : ℝ), 1 ≤ M → ∀ {Γ : Type} [Fintype Γ] (Z : product_finite_type → Γ), uniform_random_variable Z →
    ∀ (x : w.A.M.F) (R D o : ℝ), w.approximation_sequence x R D o → R ≤ 4 * sc.T ^ 2 → D ≤ 2 * g.β * sc.T →
      w.approximation_sequence (preserves_truncation Z x) (R + 1 / (2 * sc.T)) (D + M * g.β / z) (o + 1 / sc.T) := by
  refine ⟨280, fun c hc w sc g S z hm M hM Γ _ Z one_point_weighted_sum_probabilistic_independence_bounds x R D o hx hR hD => ?_⟩
  obtain ⟨⟨-, -⟩, -, -, h_bound_122, -, hΛ, -⟩ := hm.beta_T_bounds
  have hT := sc.sc_T_lower_bound
  have hz := hm.h_z_lower_bound
  have h_witness_3 := hm.kappa_z_bound
  have hSc := hm.s_bound_t
  have beta_ne_zero := g.beta_pos_x
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have obtain_hyp : (10 : ℝ) ^ 10 ≤ sc.T := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ S ^ c := pow_le_pow_left₀ (by norm_num) (by linarith) c
      _ ≤ sc.T := hSc
  have h_t_pow_le_beta_3 : sc.T ^ 35 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_bound_122
  have sc_threshold_lower : sc.T ^ 15 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_bound_122
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) sc_threshold_lower
  have beta_in_t : 2 ≤ g.β * sc.T := by nlinarith
  have hr : spectral_character_approximation.matrix_word_data.height_increment_crt.main_hypothesis_bundle_main_sieve_estimate ((g.β * sc.T) ^ 2) (4 * sc.T ^ 2) 1 := by
    refine ⟨by nlinarith, ?_, ?_, le_refl _, ⟨sc.ω, ?_⟩⟩
    · have one_minus_s_sq : 0 ≤ sc.T ^ 14 := by positivity
      have hb : 65536 * sc.T ^ 14 ≤ g.β   := by
        calc 65536 * sc.T ^ 14 ≤ sc.T     * sc.T ^ 14 := by
              apply mul_le_mul_of_nonneg_right _ one_minus_s_sq; linarith
          _ = sc.T ^ 15 := by ring
          _ ≤ g.β := sc_threshold_lower
      have e1 : (4 * sc.T ^ 2) ^ 8 = (65536 * sc.T ^ 14) * sc.T ^ 2 := by ring
      have e2 : (g.β * sc.T) ^ 2 = (g.β   * g.β) * sc.T ^ 2 := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right    _ (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]
      nlinarith
    · rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hΛ
  have hη : 1 / (8 * (4 * sc.T ^ 2)) ≤ 1 / (2 * sc.T) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have eta_le_one : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hP := spectral_character_approximation.matrix_word_data.height_increment_crt.height_increment_variant hr hx hR (by nlinarith) one_point_weighted_sum_probabilistic_independence_bounds.1 hη eta_le_one
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hSc
  have iterate_grow_bound := real_inequality_bound_log_real_inequality_bounds hT h_t_pow_le_beta_3 (by linarith) (by linarith : z ≤ sc.T)
  have h_m_le_z : g.β / z ≤ M * g.β / z := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith
  have eval_rename_sum_inr_eq_aeval_map : 2 * (1 / (2 * sc.T)) = 1 / sc.T := by
    field_simp
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hP le_rfl (by linarith) (by linarith)

end spectral_character_approximation.crt_frame_approximation.decryption_error
