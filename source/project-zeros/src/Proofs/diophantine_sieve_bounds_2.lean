module
public import Proofs.zmod_tuple_bijections
public import Proofs.entropy_sqrt_analytic_bounds
public import Proofs.shifted_filter_coefficients

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.diophantine_approximation_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.Filter

theorem constructed_object_satisfies_property_diophantine_approximation_5 (g : Parameters) {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) :
    decreasing_truncated_sequence_prop m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j => spectral_character_approximation.Filter.filter_coefficient_and_approximation.filter_coefficient_measurable i₀ kl uniform_zero_bound α j, ⟨1, fun j μ => spectral_character_approximation.Filter.filter_coefficient_and_approximation.window_function_bounded_by_one i₀ kl uniform_zero_bound α j μ⟩, ?_,
    fun j hj => funext fun μ => spectral_character_approximation.Filter.filter_coefficient_and_approximation.filter_coefficient_vanishes_beyond_degree i₀ kl uniform_zero_bound α hj μ⟩
  intro j μ
  unfold weighted_sum_sieve_constructions
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
  · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by
      rcases h1 with h | h
      · exact Or.inl ⟨h.1, by omega⟩
      · exact Or.inr ⟨h.1, by omega⟩
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    exact bot_le

theorem constructed_object_satisfies_g_property {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (h_bdd_support : i₀ + uniform_zero_bound ≤ g.K) (α : is_norm_on_R2 κ m) :
    g.consistent_weighting (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [spectral_character_approximation.Filter.filter_coefficient_and_approximation.window_function_characterization i₀ kl uniform_zero_bound α j i hμ, spectral_character_approximation.Filter.filter_coefficient_and_approximation.window_function_characterization i₀ kl uniform_zero_bound α j i hμ']
  · unfold weighted_sum_sieve_constructions
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (by have := Finset.mem_Ico.1 hi; omega)) _
    · rfl

theorem nonzero_coefficient_index_range {g : Parameters} {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (exists_compatible_beta : kl ≤ i₀) (α : is_norm_on_R2 κ m) (j : ℕ) (μ : ℝ)
    (kernel_nonzero_2 : weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + uniform_zero_bound)), μ ∈ g.pairing_map i := by
  by_contra h
  push Not at h
  apply kernel_nonzero_2
  unfold weighted_sum_sieve_constructions
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · refine Set.indicator_of_notMem (h i ?_) _
    rw [show i₀ - kl + (kl + uniform_zero_bound) = i₀ + uniform_zero_bound by omega]
    exact hi
  · rfl

theorem exists_prime_in_interval {ε : ℝ} (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    ∃ q₀ : ℕ, q₀.Prime ∧ 3 / ε < q₀ ∧ (q₀ : ℝ) ≤ 8 / ε := by
  have hn : ⌈3 / ε⌉₊ ≠ 0 := by
    have : 0 < 3 / ε := by positivity
    exact (Nat.ceil_pos.2 this).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
  refine ⟨p, hp, lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt), ?_⟩
  have h1 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℝ) := by exact_mod_cast hle
  have h2 : (⌈3 / ε⌉₊ : ℝ) < 3 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h4 : 8 / ε = 6 / ε + 2 * (1 / ε) := by ring
  have h5 : 6 / ε = 2 * (3 / ε) := by ring
  linarith

theorem ceil_log_8_5_le_K {ε η T : ℝ} {q₀ kl uniform_zero_bound : ℕ} (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1 / 10) (hη : 0 < η)
    (eta_le_one : η ≤ 1 / 10) (hT : 100 ≤ T) (hq : 3 / ε < q₀) (exists_compatible_beta : kl = ⌈Real.log ε⁻¹ / η⌉₊)
    (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) :
    Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have h_last_bound_3 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hε, by linarith⟩)
  have kl_lower_bound : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
    rw [exists_compatible_beta]; exact Nat.ceil_lt_add_one (div_nonneg h_last_bound_3 hη.le)
  have val_lt_log : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := by
    rw [h_coeff_integrality]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hsum : ((kl + uniform_zero_bound : ℕ) : ℝ) * η ≤ Real.log (2 / ε) + 1 / 5 := by
    push_cast
    have e1 : (kl : ℝ) * η ≤ Real.log ε⁻¹ + η := by
      have := mul_le_mul_of_nonneg_right kl_lower_bound.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have e2 : (uniform_zero_bound : ℝ) * η ≤ Real.log 2 + η := by
      have := mul_le_mul_of_nonneg_right val_lt_log.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have eval_rename_sum_inr_eq_aeval_map : Real.log (2 / ε) = Real.log 2 + Real.log ε⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
    rw [eval_rename_sum_inr_eq_aeval_map]
    linarith
  have h_exp_bound_19 : Real.exp (1 / 5) ≤ 123 / 100 := by
    have h5 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have hb : Real.exp (1 / 5) ^ 5 ≤ (123 / 100 : ℝ) ^ 5 := by
      rw [h5]; norm_num at he ⊢; linarith
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 hb
  calc Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ Real.exp (Real.log (2 / ε) + 1 / 5) := Real.exp_le_exp.2 hsum
    _ = 2 / ε * Real.exp (1 / 5) := by rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ 2 / ε * (123 / 100) := mul_le_mul_of_nonneg_left h_exp_bound_19 (by positivity)
    _ ≤ 3 / ε * (1 - 1 / T) := by
        have h1 : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
        have h2 : 2 / ε * (123 / 100) = 3 / ε * (246 / 300) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ q₀ * (1 - 1 / T) := by
        have h1 : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
        exact mul_le_mul_of_nonneg_right hq.le (by linarith)

theorem bound_on_exponential_sum {T p : ℝ} (hT : 100 ≤ T) (hp0 : 0 ≤ p) (hp : p ≤ (T ^ 28)⁻¹) :
    entropy_growth_bound p (4 * T) ≤ (T ^ 6)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < i := inv_pos.2 valuation_subring_integral
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have hp' : p ≤ i ^ 28 := by rw [hi, inv_pow]; exact hp
  have ne_proof : p ≤ 1 / 2 := hp'.trans (by
    have : i ^ 28 ≤ i := pow_le_of_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi.le (by linarith) (by norm_num)
    linarith)
  have hb := spectral_character_approximation.jacobian_chart_compatibility_lifting.entropy_sqrt_analytic_bounds.bin_entropy_le_sqrt_entropy_sqrt_analytic_bounds hp0 ne_proof
  have hs : Real.sqrt p ≤ i ^ 14 := by
    calc Real.sqrt p ≤ Real.sqrt ((i ^ 14) ^ 2) := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hp')
      _ = i ^ 14 := Real.sqrt_sq (by positivity)
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (i ^ 6) ^ 2 := by
    have h1 : p * (4 * T) ≤ i ^ 28 * (4 * T) := mul_le_mul_of_nonneg_right hp' (by positivity)
    have h2 : i ^ 28 * (4 * T) = 4 * i ^ 27 := by
      calc i ^ 28 * (4 * T) = 4 * i ^ 27 * (T * i) := by ring
        _ = 4 * i ^ 27 := by rw [hTi, mul_one]
    have h3 : i ^ 27 ≤ i ^ 14 := pow_le_pow_of_le_one kernel_preservation_bounded_height_polynomials_and_eigenform_exi.le (by linarith) (by norm_num)
    have h4 : i ^ 14 = i ^ 12 * i ^ 2 := by ring
    have h5 : i ^ 2 ≤ 1 / 10000 := by nlinarith
    have reduction_coordinate_height_dichotomy : (i ^ 6) ^ 2 = i ^ 12 := by ring
    have h7 : 0 ≤ i ^ 12 := by positivity
    rw [reduction_coordinate_height_dichotomy]
    nlinarith
  unfold entropy_growth_bound
  calc Real.sqrt (Real.binEntropy p + p * (4 * T)) ≤ Real.sqrt ((i ^ 6) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = i ^ 6 := Real.sqrt_sq (by positivity)
    _ = (T ^ 6)⁻¹ := by rw [hi, inv_pow]

theorem sqrt_and_linear_bound {T M f : ℝ} (hT : 100 ≤ T) (omega1_relation : 0 ≤ M) (hM : M ≤ T) (rational_in_zmultiples_implies_zero : 0 ≤ f)
    (hf : f ≤ (T ^ 6)⁻¹) :
    Real.sqrt M * (50 * ((4 * T) ^ (3 + 1))⁻¹) + M * (20 * ((4 * T) ^ (3 + 1))⁻¹ + 20 * f) ≤ (T ^ 2)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  set i : ℝ := T⁻¹ with hi
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < i := inv_pos.2 valuation_subring_integral
  have hi1 : i ≤ 1 / 100 := by rw [hi, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have hTi : T * i = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have b_mem_m : Real.sqrt M ≤ T := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq valuation_subring_integral.le
  have he : ((4 * T) ^ (3 + 1))⁻¹ = i ^ 4 / 256 := by
    rw [hi, mul_pow, mul_inv, inv_pow]; norm_num; ring
  have hf' : f ≤ i ^ 6 := by rw [hi, inv_pow]; exact hf
  rw [he, show (T ^ 2)⁻¹ = i ^ 2 by rw [hi, inv_pow]]
  have h1 : Real.sqrt M * (50 * (i ^ 4 / 256)) ≤ T * (50 * (i ^ 4 / 256)) :=
    mul_le_mul_of_nonneg_right b_mem_m (by positivity)
  have h2 : M * (20 * (i ^ 4 / 256) + 20 * f) ≤ T * (20 * (i ^ 4 / 256) + 20 * i ^ 6) := by
    apply mul_le_mul hM (by linarith) (by positivity) valuation_subring_integral.le
  have h3 : T * (50 * (i ^ 4 / 256)) + T * (20 * (i ^ 4 / 256) + 20 * i ^ 6) =
      (T * i) * (70 / 256 * i ^ 3 + 20 * i ^ 5) := by ring
  rw [hTi, one_mul] at h3
  have h4 : 70 / 256 * i ^ 3 + 20 * i ^ 5 ≤ i ^ 2 := by
    have a1 : i ^ 3 = i ^ 2 * i := by ring
    have a2 : i ^ 5 = i ^ 2 * (i * i * i) := by ring
    have a3 : i * i * i ≤ 1 / 1000000 := by
      have : i * i ≤ 1 / 10000 := by nlinarith
      nlinarith
    have a_le_t_minus_invR_times_J_with_Q : 0 ≤ i ^ 2 := by positivity
    rw [a1, a2]
    nlinarith
  linarith

theorem nested_sqrt_bound {T e o H : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹)
    (ho : o ≤ (T ^ 2)⁻¹) (h_alg_indep_apply : 0 ≤ H) (hH : H ≤ T ^ 2) :
    2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt H)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have analytic_approx : (1296 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (1296 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  clear hT
  have valuation_subring_integral : 0 < T := by linarith
  set s : ℝ := Real.sqrt T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 valuation_subring_integral
  have hss : s * s = T := Real.mul_self_sqrt valuation_subring_integral.le
  have s_lower_bound : 36 ≤ s := by
    rw [hs]; calc (36 : ℝ) = Real.sqrt (36 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by norm_num; linarith)
  have h_exp_bound_35 : Real.sqrt H ≤ T := by
    calc Real.sqrt H ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt hH
      _ = T := Real.sqrt_sq valuation_subring_integral.le
  have iterated_tower_bounds_2 : (T ^ 2)⁻¹ = 1 / (s * s * (s * s)) := by rw [← hss]; ring
  have opaque_X_property_from_group_data : 2 * o + 2 * e * Real.sqrt H ≤ (2 / s) ^ 2 := by
    have h1 : 2 * e * Real.sqrt H ≤ 2 * (T ^ 2)⁻¹ * T := by
      have := mul_le_mul he h_exp_bound_35 (Real.sqrt_nonneg _) (by positivity)
      nlinarith
    have h2 : 2 * (T ^ 2)⁻¹ * T = 2 / (s * s) := by rw [← hss]; field_simp
    have h3 : (T ^ 2)⁻¹ ≤ 1 / (s * s) := by
      rw [iterated_tower_bounds_2]; apply one_div_le_one_div_of_le (by positivity); nlinarith
    have h4 : (2 / s) ^ 2 = 4 / (s * s) := by field_simp; ring
    rw [h4]
    have h5 : 2 * o ≤ 2 / (s * s) := by
      have : 2 / (s * s) = 2 * (1 / (s * s)) := by ring
      rw [this]; linarith
    have reduction_coordinate_height_dichotomy : 4 / (s * s) = 2 / (s * s) + 2 / (s * s) := by ring
    linarith
  have hsq : Real.sqrt (2 * o + 2 * e * Real.sqrt H) ≤ 2 / s := by
    calc Real.sqrt (2 * o + 2 * e * Real.sqrt H) ≤ Real.sqrt ((2 / s) ^ 2) := Real.sqrt_le_sqrt opaque_X_property_from_group_data
      _ = 2 / s := Real.sqrt_sq (by positivity)
  have coroot_commutes_with_other_e : e ≤ 1 / s := by
    refine he.trans ?_
    rw [iterated_tower_bounds_2]; apply one_div_le_one_div_of_le hs0; nlinarith
  have hL : 2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt H)) ≤ 6 / s := by
    have : 6 / s = 2 * (1 / s + 2 / s) := by ring
    rw [this]; linarith
  refine hL.trans ?_
  have hq : T ^ (-((1 / 3 : ℝ) ^ 5)) = s⁻¹ * T ^ ((1 : ℝ) / 2 - (1 / 3 : ℝ) ^ 5) := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]; ring_nf
  rw [hq, div_eq_mul_inv, mul_comm 6]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hs0.le)
  have one_minus_s_sq : T ^ ((1 : ℝ) / 4) ≤ T ^ ((1 : ℝ) / 2 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine le_trans ?_ one_minus_s_sq
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ^ 4 ≤ (T ^ ((1 : ℝ) / 4)) ^ 4 := by
    have bounded_rational_projection_from_linear_map : (T ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    rw [bounded_rational_projection_from_linear_map]; linarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 reduction_coordinate_height_dichotomy

end spectral_character_approximation.diophantine_approximation_2
