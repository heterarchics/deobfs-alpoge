module
public import Proofs.galois_field_sieve
public import Proofs.galois_field_decomposition
public import Proofs.regularized_error_step
public import Proofs.field_galois_approximation_2
public import Proofs.approximation_bound_monotonicity
public import Proofs.weight_perturbation_sieve
public import Proofs.fiber_counting_field_sieve
public import Proofs.lipschitz_reduction_sieve
public import Proofs.projection_contraction_props
public import Proofs.power_inequality_bounds_2
public import Proofs.taylor_companion_matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

private theorem beta_Z_power_decay {c : ℕ} {T lam lo hi S : ℝ} (hD : power_scale_inequalities.matrix_step_function_data_structure c T lam lo hi S) :
    3 * (Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S) ≤ 1 / (2 * T) := by
  have hT := hD.ten_pow_5_le_T
  have valuation_subring_integral : 0 < T := by linarith
  have hA : 0 < 100 * T ^ 2 := by positivity
  have h1 : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ hA hD.hundred_t_sq_le_s
  have hu : (100 * T ^ 2)⁻¹ = 1 / 100 * T⁻¹ ^ 2 := by ring
  have boolean_component_weight : 1 / (2 * T) = 1 / 2 * T⁻¹ := by ring
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < T⁻¹ := inv_pos.2 valuation_subring_integral
  have hi1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hu] at h1 ⊢
  have hsq : Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ 3 / 20 * T⁻¹ := by
    calc Real.sqrt (1 / 100 * T⁻¹ ^ 2 + 1 / S) ≤ Real.sqrt ((3 / 20 * T⁻¹) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [h1, sq_nonneg T⁻¹])
      _ = 3 / 20 * T⁻¹ := Real.sqrt_sq (by positivity)
  rw [boolean_component_weight]
  nlinarith [hsq, h1, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hi1]

set_option maxHeartbeats 800000 in
theorem galois_field_property_implies_nonempty_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : prime_detection_prop L) :
    galois_field_nonempty_condition L := by
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := h
  refine ⟨power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4), ?_⟩
  intro w β T hT h_case n j lam lo hi Y Y₀ ω q _ norm_eq_self_2 hjn is_homogeneous hlo hlh hhi hwi h_log_height_bound h_log_y_eq hΛ frobenius_power_eq h_q_exists_3
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (100 * T ^ 2) ^ (power_of_two_bound_approximation_framework + 4 + 1) := ⟨_, rfl⟩
  have kernel_nonzero_2 : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [he, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero_2
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have hc0 : power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) ≠ 0 := by have := power_scale_inequalities.scale_bound_at_least_one (power_of_two_bound_approximation_framework + 4); omega
  have h_lam_bound : T ≤ lam := (le_self_pow₀ analytic_approx hc0).trans is_homogeneous
  have sigmoid_lt_one_x : (1 : ℝ) ≤ lam := by linarith
  have h_log_bound_122 : lam ≤ lam ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) := le_self_pow₀ sigmoid_lt_one_x hc0
  have one_le_pow_9 : (1 : ℝ) ≤ lam ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) := one_le_pow₀ sigmoid_lt_one_x
  have hwi_first := (hwi P₀ hP₀).1
  have h_second_4 := (hwi P₀ hP₀).2
  have h_dot_product_pos : 0 < Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.prime_lower_bound_2 P₀ hP₀
    linarith
  have h_exp_bound_15 : Y ≤ Real.exp T := by
    rw [← Real.exp_log h_dot_product_pos]; exact Real.exp_le_exp.2 h_log_y_eq
  have hD : power_scale_inequalities.matrix_step_function_data_structure (power_of_two_bound_approximation_framework + 4) T lam lo hi S := ⟨hT, is_homogeneous, hlo, hlh, hhi, by linarith, hS⟩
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
      _ ≤ Y ^ n * lam ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) := le_mul_of_one_le_right h_strict_witness one_le_pow_9
      _ ≤ q := frobenius_power_eq
  have hS0 : 0 < S := by linarith [hD.S_at_least_1]
  have h_indep_family_2 : (1 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have h_t_upper_bound : T ≤ 100 * T ^ 2 := by nlinarith
  have lam_ge_hundred : (100 : ℝ) ≤ 100 * T ^ 2 := by nlinarith
  have hcard : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := main_construction_data_additive_combinatorics_sieve.card_D_le_bound w
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (Nat.cast_nonneg _) hcard
  have h_support_bound_8 : w.supported_by_K_only ^ 10 ≤ S := by
    calc w.supported_by_K_only ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ spec_map_comp_eq h_case 10
      _ = (T ^ 2) ^ 5 := by ring
      _ ≤ (100 * T ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by nlinarith) 5
      _ ≤ (100 * T ^ 2) ^ (power_of_two_bound_approximation_framework + 4 + 1) := pow_le_pow_right₀ h_indep_family_2 (by omega)
      _ = S := hS.symm
  have hIn : w.tendsto_to_zero_transverse_tendsto ω := h_log_height_bound.2.1
  have hreg : w.ultrafilter_growth_data ω S ((hi * S) ^ 50) :=
    ⟨⟨by nlinarith [hD.hundred_t_sq_le_s], hD.S_pow_50_le_hi_S_pow_50, hD.log_hi_S_pow_50_le_S, hD.power_product_le_lambda_scaled_exponent.trans hΛ⟩, hIn, h_support_bound_8⟩
  have hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun (_ : Nat.Primes) (_ : Unit) => sigma_reindexed_sum j (Set.Ioc lo hi)) := by
    refine ⟨fun P _ => ⟨fun _ => cone_ball hjn measurableSet_Ioc, fun _ m μ => ?_⟩, by simpa using hD.S_at_least_1,
      fun P hP => (log_height_bound_9 P hP).trans hD.t_le_s⟩
    have h1 : ((sigma_reindexed_sum j (Set.Ioc lo hi) m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast le_one_additive_combinatorics_sieve j _ m μ
    linarith [hD.S_at_least_1]
  have h_good_regime : w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : Unit => q) := fun _ => ⟨by
    calc (Fintype.card w.D : ℝ) * Real.log q ≤ T * T :=
          mul_le_mul (hcard.trans h_case) h_log_inverse_eq (Real.log_natCast_nonneg q) (by linarith)
      _ = T ^ 2 := by ring
      _ ≤ 100 * T ^ 2 := by linarith [sq_nonneg T]
      _ ≤ S := hD.hundred_t_sq_le_s, fun P hP => by
    calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ) : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ Y ^ n * lam ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) := mul_le_mul (h_find_spec P hP) hD.four_S_pow_20_le_lam_pow_c (by positivity) h_strict_witness
      _ ≤ q := frobenius_power_eq⟩
  have h_continuous_3 : (100 * T ^ 2) ^ power_of_two_bound_approximation_framework ≤ (100 * T ^ 2) ^ (power_of_two_bound_approximation_framework + 4) := pow_le_pow_right₀ h_indep_family_2 (by omega)
  have h_power_ineq_5 : (hi * S) ^ power_of_two_bound_approximation_framework ≤ (hi * S) ^ (power_of_two_bound_approximation_framework + 4) := pow_le_pow_right₀ hD.one_le_hi_s (by omega)
  have h_ratio_nonneg : 0 ≤ hi := by linarith [hD.one_le_hi]
  have has_fderiv_series : w.compatibility_condition_extension_data_boundedness ω S n (fun (_ : Nat.Primes) (_ : Unit) => sigma_reindexed_sum j (Set.Ioc lo hi)) β (fun _ => q)
      (hi * (100 * T ^ 2) ^ power_of_two_bound_approximation_framework) (100 * T ^ 2)⁻¹ := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hz : (fun (_ : Nat.Primes) (_ : Unit) => sigma_reindexed_sum 0 (Set.Ioc lo hi)) = 0 := by
        funext P u
        exact zero_eq_zero_additive_combinatorics_sieve _
      rw [hz]
      intro X _
      exact (w.trivial_field_galois_approximation ω hS0.le n _).mono (mul_nonneg h_ratio_nonneg (pow_nonneg (by linarith) _)) (by positivity)
    · have hinv : (T ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4))⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos (one_le_pow₀ analytic_approx)
      have h_y_pos : (0 : ℝ) ≤ Y₀ := Nat.cast_nonneg _
      have hp_mid : (Y₀ : ℝ) < ((P₀ : ℕ) : ℝ) := by exact_mod_cast (h_log_height_bound.1 P₀ hP₀).1
      have h_mid_2 : (Y₀ : ℝ) ≤ Y := by linarith
      have h_lam_bound_2 : lam ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) ≤ 2 * Y₀ := by
        nlinarith [(h_log_height_bound.1 P₀ hP₀).2, mul_le_of_le_one_right h_y_pos hinv]
      have hSc : (S ^ (power_of_two_bound_approximation_framework + 4))⁻¹ ≤ (S ^ power_of_two_bound_approximation_framework)⁻¹ :=
        inv_anti₀ (pow_pos hS0 _) (pow_le_pow_right₀ hD.S_at_least_1    (by omega))
      have volume_real_thin_eq : w.field_approximation_condition_field_sieve_construction ω Y₀ (S ^ power_of_two_bound_approximation_framework)⁻¹ := main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (hD.inv_T_pow_c_le_inv_S_pow_c.trans hSc) h_log_height_bound
      have h_log_two_nonneg : (n : ℝ) * Real.log (2 * Y₀) ≤ 100 * T ^ 2 :=  by
        have h2p : (0 : ℝ) < 2 * Y₀ := by linarith
        have hl : Real.log (2 * Y₀) ≤ 1 + T := by
          have e := Real.log_le_log h2p (by linarith : (2 : ℝ)     * Y₀ ≤ 2 * Y)
          rw [Real.log_mul (by norm_num) h_dot_product_pos.ne'] at e
          linarith [Real.log_two_lt_d9]
        have h_last_bound_3 : 0 ≤ Real.log (2 * Y₀) := Real.log_nonneg (by linarith)
        calc (n : ℝ) * Real.log (2 * Y₀) ≤ T * (1 + T) := mul_le_mul norm_eq_self_2 hl h_last_bound_3 (by linarith)
          _ ≤ 100 * T ^ 2 := by nlinarith
      have h_trace_mem : (hi * S) ^ (power_of_two_bound_approximation_framework + 4) ≤ Y₀ := by linarith [hD.two_hi_S_pow_c_le_lam_pow_c]
      have hq' : (Y₀ : ℝ) ^ n * (hi * S) ^ (power_of_two_bound_approximation_framework + 4) ≤ q :=
        (mul_le_mul (pow_le_pow_left₀ h_y_pos h_mid_2 n) hD.hi_S_pow_c_le_lam_pow_c
          (pow_nonneg (by linarith [hD.one_le_hi_s]) _) h_strict_witness).trans frobenius_power_eq
      have hq'' : (Y₀ : ℝ) ^ n * (hi * S) ^ power_of_two_bound_approximation_framework ≤ q :=
        (mul_le_mul_of_nonneg_left h_power_ineq_5 (pow_nonneg h_y_pos n)).trans hq'
      have hr1 : 1 ≤ S * hi / lo := by
        rw [le_div_iff₀ hD.lo_pos_and_le_upper, one_mul]
        exact hlh.le.trans (le_mul_of_one_le_left h_ratio_nonneg hD.S_at_least_1)
      have h_ratio_in_oval : (S * hi / lo) ^ power_of_two_bound_approximation_framework ≤ lo :=
        (pow_le_pow_right₀ hr1 (by omega)).trans hD.exp_decay_bound_applied
      have bound_inequality_2 : (q : ℝ) ≤ Real.exp (100 * T ^ 2) := h_q_exists_3.trans (Real.exp_le_exp.2 h_t_upper_bound)
      exact hW w ω β S ((hi * S) ^ 50) (100 * T ^ 2) lo hi Y₀      n j q hreg (h_case.trans h_t_upper_bound) lam_ge_hundred
        (h_continuous_3.trans hD.hundred_T_sq_pow_c_le_S) volume_real_thin_eq h_log_two_nonneg hj hjn hD.one_le_lo h_ratio_in_oval hlh (h_power_ineq_5.trans h_trace_mem)
        (h_power_ineq_5.trans (hD.hi_S_pow_c_le_lam_pow_c.trans hΛ)) hq'' bound_inequality_2
  have he1 : (100 * T ^ 2)⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos h_indep_family_2
  have hB : hi * (100 * T ^ 2) ^ power_of_two_bound_approximation_framework ≤ (hi * S) ^ 50 :=
    (mul_le_mul_of_nonneg_left h_continuous_3 h_ratio_nonneg).trans hD.hi_times_hundred_T_sq_pow_c_le_hi_S_pow_50
  have h_last_component_19 := has_fderiv_series.exit hreg hst h_good_regime hB (by positivity) he1
  have apply_extension : ∀ X : product_finite_type → vec_mod_q w.D q, uniform_random_variable X → ∀ P ∈ ω.S, ∃ E : product_finite_type → ZMod ((P : ℕ) ^ n),
      w.good_reduction_condition_field_sieve_construction P n (delta_i S) E (w.twisted_module_map β X) := by
    intro X hX P hP
    have hSp : P ∈ w.multiplicative_submultiplicative := hIn (Finset.mem_coe.2 hP)
    obtain ⟨E, hE⟩ := w.v_mod_p_reduction hSp (n := n) (β := β) hX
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
  obtain ⟨ζ⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.error_increment_step (cone_ball hjn measurableSet_Ioc) (ϱ := 1)
    (fun i μ => le_one_additive_combinatorics_sieve j _ i μ) (S := T) log_height_bound_9 hD.le_inv_T_pow4 hD.inv_T_pow4_le_one_fourth apply_extension h_last_component_19
  have h_sum_bound_3 := beta_Z_power_decay hD
  have h_comp_cond := hD.sqrt_three_tau_power_bound
  have valuation_subring_integral : 0 < T := by linarith
  have e2 : 1 / (2 * T) + 1 / (2 * T) = T⁻¹ := by ring
  have hTi : 0 ≤ T⁻¹ := inv_nonneg.2 valuation_subring_integral.le
  have h_log_height_sum : hi * (100 * T ^ 2) ^ power_of_two_bound_approximation_framework + S ^ 30 ≤ lam * T ^ power_scale_inequalities.base_threshold_constant (power_of_two_bound_approximation_framework + 4) := by
    nlinarith [hD.log_product_le_pow, mul_le_mul_of_nonneg_left h_continuous_3 h_ratio_nonneg]
  obtain ⟨ζ', -⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w ζ hD.sqrt_power_bound h_log_height_sum
    (by simp only [NNReal.coe_one, mul_one]; linarith) le_rfl (by linarith)
  exact ⟨ζ'⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
