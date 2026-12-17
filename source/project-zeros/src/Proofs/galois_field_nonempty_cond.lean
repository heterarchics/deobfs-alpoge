module
public import Proofs.prime_detection_prop
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.equidistribution_transform
public import Proofs.approximation_bound_monotonicity
public import Proofs.weight_perturbation_sieve
public import Proofs.additive_comb_sieve
public import Proofs.rational_approx_construction
public import Proofs.power_inequality_bounds_2
public import Proofs.taylor_companion_matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem galois_field_property_implies_nonempty_condition (h : prime_detection_prop) : galois_field_nonempty_condition := by
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := h
  refine ⟨power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework, ?_⟩
  intro w T hT n j lam lo hi Y Y₀ ω q _ norm_eq_self_2 hjn is_homogeneous hlo hlh hhi hwi h_log_height_bound h_log_y_eq hΛ frobenius_power_eq h_q_exists_3
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (power_of_two_bound_approximation_framework + 1) := ⟨_, rfl⟩
  have kernel_nonzero_2 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero_2
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have hc0 : power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework ≠ 0 := by have := power_scale_inequalities.scale_bound_at_least_one power_of_two_bound_approximation_framework; omega
  have h_lam_bound : T ≤ lam := (le_self_pow₀ analytic_approx hc0).trans is_homogeneous
  have sigmoid_lt_one_x : (1 : ℝ) ≤ lam := by linarith
  have h_log_bound_122 : lam ≤ lam ^ power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework := le_self_pow₀ sigmoid_lt_one_x hc0
  have one_le_pow_9 : (1 : ℝ) ≤ lam ^ power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework := one_le_pow₀ sigmoid_lt_one_x
  have hwi_first := (hwi P₀ hP₀).1
  have h_second_4 := (hwi P₀ hP₀).2
  have h_dot_product_pos : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.prime_lower_bound_2 P₀ hP₀
    linarith
  have h_exp_bound_15 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_dot_product_pos]; exact Real.exp_le_exp.2 h_log_y_eq
  have hD : power_scale_inequalities.matrix_step_function_data_structure power_of_two_bound_approximation_framework T lam lo hi S := ⟨hT, is_homogeneous, hlo, hlh, hhi, by linarith, hS⟩
  have pos_power_term : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_log_inverse_eq : Real.log q ≤ T := (Real.log_le_iff_le_exp pos_power_term).2 h_q_exists_3
  have h_strict_witness : 0 ≤ Y ^ n := pow_nonneg h_dot_product_pos.le n
  have h_find_spec : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := fun P hP =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hwi P hP).2 n
  have log_height_bound_9 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ T := by
    intro P hP
    have hq_inv : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
    rw [← Real.log_pow]
    refine le_trans (Real.log_le_log (pow_pos hq_inv n) ?_) h_log_inverse_eq
    calc ((P : ℕ) : ℝ) ^ n ≤ Y ^ n := h_find_spec P hP
      _ ≤ Y ^ n * lam ^ power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework := le_mul_of_one_le_right h_strict_witness one_le_pow_9
      _ ≤ q := frobenius_power_eq
  have hS0 : 0 < S := by linarith [hD.S_at_least_1]
  have hreg : ultrafilter_growth_data ω S ((hi * S) ^ 50) :=
    ⟨by nlinarith [hD.hundred_t_sq_le_s], hD.S_pow_50_le_hi_S_pow_50, hD.log_hi_S_pow_50_le_S, hD.power_product_le_lambda_scaled_exponent.trans hΛ⟩
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun (_ : Nat.Primes) (_ : Unit) => sigma_reindexed_sum j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => cone_ball hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.S_at_least_1,
      fun P hP => (log_height_bound_9 P hP).trans hD.t_le_s⟩
    have h1 : ((sigma_reindexed_sum j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast le_one_additive_combinatorics_sieve j _ m μ
    linarith [hD.S_at_least_1]
  have h_good_regime : parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) := fun _ => ⟨h_log_inverse_eq.trans hD.t_le_s, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework := mul_le_mul (h_find_spec P hP) hD.four_S_pow_20_le_lam_pow_c (by positivity) h_strict_witness
      _ ≤ q := frobenius_power_eq⟩
  have h_indep_family_2 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have has_fderiv_series : w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => sigma_reindexed_sum j (Set.Ioc lo hi)) (fun _ => q)
      (hi * (100 * T ^ 2) ^ power_of_two_bound_approximation_framework) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => sigma_reindexed_sum 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact zero_eq_zero_additive_combinatorics_sieve _
      rw [hz]
      intro X _
      exact (w.trivial_field_galois_approximation ω hS0.le n _).mono
        (mul_nonneg (by linarith [hD.one_le_hi]) (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ analytic_approx)
      have h_y_pos : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have hp_mid : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_log_height_bound P₀ hP₀).1
      have h_mid_2 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_lam_bound_2 : lam ^ power_scale_inequalities.base_threshold_constant power_of_two_bound_approximation_framework ≤ 2 * Y₀ := by
        nlinarith [(h_log_height_bound P₀ hP₀).2, mul_le_of_le_one_right h_y_pos hinv]
      have volume_real_thin_eq : ω.frame_prop_condition Y₀ (S ^ power_of_two_bound_approximation_framework)⁻¹ := fun P hP =>
        ⟨(h_log_height_bound P hP).1, (h_log_height_bound P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith [hD.inv_T_pow_c_le_inv_S_pow_c]) h_y_pos)⟩
      have h_log_two_nonneg : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T   ^ 2 := by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2    : ℝ) * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_dot_product_pos.ne'] at e
          linarith [Real.log_two_lt_d9]
        have h_last_bound_3 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) :=    mul_le_mul norm_eq_self_2 hl h_last_bound_3 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_trace_mem : (hi * S) ^ power_of_two_bound_approximation_framework ≤ Y₀ := by linarith [hD.two_hi_S_pow_c_le_lam_pow_c]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ power_of_two_bound_approximation_framework ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_y_pos h_mid_2 n) hD.hi_S_pow_c_le_lam_pow_c
          (pow_nonneg (by linarith [hD.one_le_hi_s]) _) h_strict_witness).trans frobenius_power_eq
      have bound_inequality_2 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_q_exists_3.trans (Real.exp_le_exp.2 (by nlinarith))
      exact hW w ω S ((hi * S) ^ 50) (100 * T ^ 2) lo hi     Y₀ n j q hreg (by nlinarith) hD.hundred_T_sq_pow_c_le_S volume_real_thin_eq h_log_two_nonneg
        hj hjn hD.one_le_lo hD.exp_decay_bound_applied hlh h_trace_mem (hD.hi_S_pow_c_le_lam_pow_c.trans hΛ) hq' bound_inequality_2
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_indep_family_2
  have h_last_component_19 := main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.exit hreg hst h_good_regime hD.hi_times_hundred_T_sq_pow_c_le_hi_S_pow_50 (by positivity) he1 has_fderiv_series
  have apply_extension : ∀ X : product_finite_type → ZMod q, uniform_random_variable X → ∀ P ∈ ω.S, ∃ E : product_finite_type → ZMod ((P : ℕ) ^ n), exceptional_set_density_prop (delta_i S) E (lift_vec_to_O X) := by
    intro X hX P hP
    obtain ⟨E, hE⟩ := v_mod_p_reduction (m := (P : ℕ) ^ n) hX
    refine ⟨E, hE.mono ?_⟩
    have hf := (h_good_regime ()).2 P hP
    have s_pow_20_pos : (0 : ℝ) < S ^ 20 := pow_pos hS0 20
    have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n
    unfold delta_i
    rw [inv_pow, div_le_iff₀ pos_power_term]
    push_cast
    calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (S ^ 20 * ((P : ℕ) : ℝ) ^ n) := (inv_mul_cancel_left₀ s_pow_20_pos.ne' _).symm
      _ ≤ (S ^ 20)⁻¹ * q :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg commuting_prod_ne_zero s_pow_20_pos.le]) (inv_nonneg.2 s_pow_20_pos.le)
  obtain ⟨ζ⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.error_increment_step (cone_ball hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => le_one_additive_combinatorics_sieve j _ i μ) (S := T) log_height_bound_9 hD.le_inv_T_pow4 hD.inv_T_pow4_le_one_fourth apply_extension h_last_component_19
  have h_sum_bound_3 := hD.bound_N_times_T_inv
  have h_comp_cond := hD.sqrt_three_tau_power_bound
  have valuation_subring_integral : 0 < T := by linarith
  have e : 1 / (4 * T) + 1 / (2 * T) = 3 / 4 * T⁻¹ := by field_simp; ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 valuation_subring_integral.le
  have bounded_rational_projection_from_linear_map : 1 / (4 * T) = 1 / 4 * T⁻¹ := by field_simp
  obtain ⟨ζ', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w ζ hD.sqrt_power_bound hD.log_product_le_pow
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end additive_combinatorics_sieve
