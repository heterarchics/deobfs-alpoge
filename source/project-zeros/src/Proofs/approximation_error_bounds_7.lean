module
public import Proofs.sieve_weight_function
public import Proofs.scaled_depth_intervals

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

open additive_combinatorics_sieve.CoefficientData sieve_disjointness_and_threshold_equivalence scaled_depth_weight_intervals
open scoped NNReal

section
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA exponential_map_definition : ℕ → ℕ}

theorem approximation_agrees_on_small_mu (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA exponential_map_definition) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA exponential_map_definition)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.beta_times_exponential L) :
    weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a d μ =
      (make_tile hT α a α.isLt).truncated_indicator_sum (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have hr := hT.mem_projective_bounded_iff α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos_x
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have sym_implies := positive_for_large_m hm
  have hj : g.beta_times_exponential L = g.β * Real.exp (L * g.η) := rfl
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_m_le_12 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.size_bound_3
  have h_ratio_bound_11 : r α * wd / (2 * k) ≤ g.beta_times_exponential L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_wd_eq.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [vanishes_outside_range hR hT hE α a d (Or.inl hμβ),
      outside_all_intervals _ (fun i _ => mu_not_in_interval_below_beta hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := exists_interval_containing_mu hμβ (by rw [← hj]; exact hμ)
  have ideal_restriction_norm_bound : (make_tile hT α a α.isLt).truncated_indicator_sum L d μ =
      if d < (make_tile hT α a α.isLt).min_remainder i₀ then 1 else 0 := in_interval_case _ hmem hi₀
  rw [in_interval_case _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold weight_function_def_additive_combinatorics_sieve
  rw [ideal_restriction_norm_bound, at_zero_dim]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := sieve_sum_vanishes_for_small_mu (m := m) h_wd_eq hr0 hk hμs d
    have hφ : lower_test_function g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans h_ratio_bound_11)
    rw [hW, hφ, zero_div, at_zero_scaled_depth_weight_intervals, at_zero_scaled_depth_weight_intervals, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 h_wd_eq)]
    linarith
  have htop : exponential_map_definition α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (exponential_map_definition α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ exponential_map_definition α by omega)) g.h_eta_pos_4.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.exp_bound_2
    unfold Parameters.exponential_eta at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have mu_ne_zero : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have coeff_map_2 := mul_le_mul_of_nonneg_left h5 mu_ne_zero.le
    have homogeneous_ideal_mem := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [coefficient_low_range hT α.isLt hi₀ htop]
  by_cases hd : d < composite_parameter_function m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ composite_parameter_function m (2 ^ h) k a := by unfold composite_parameter_function threshold_time; omega
    have moller_character_formula : d ≠ 0 := by omega
    have hM : weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d ≤ scaled_depth_param (m_div_four_minus_one m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := threshold_implication_forward (m_div_four_minus_one_at_least_two hm) (scaled_depth_param_nonneg hm _ _)
        (div_pos hμ0 (mul_pos hr0 h_wd_eq)) hc
      have h2 : threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) a) (μ / (r α * wd)) ≤
          threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        clamped_count_antitone_in_mu _ _ hy
      unfold composite_parameter_function at hd
      omega
    rw [if_neg moller_character_formula, add_zero,
      below_threshold hA sym_implies ((sieve_sum_bounded_by_rescaled_weighted_log_sum m k h_wd_eq hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem approximation_error_bound_d0_large_mu (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA exponential_map_definition) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA exponential_map_definition)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.beta_times_exponential L < μ) :
    ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a 0 μ : ℝ) -
        ((make_tile hT α a α.isLt).truncated_indicator_sum (iA α) 0 μ : ℝ)) ^ 2 ≤
      (clamped_linear_ramp (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have hr := hT.mem_projective_bounded_iff α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos_x
  have hti := hT.tiles α α.isLt
  have hj : g.beta_times_exponential L = g.β * Real.exp (L * g.η) := rfl
  have h_beta_eq : g.β < g.beta_times_exponential L := by
    have hL : (0 : ℝ) < L := by have := hT.L_pos; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.h_eta_pos_4
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have h_theta_in_set : (make_tile hT α a α.isLt).truncated_indicator_sum L 0 μ = 0 :=
    outside_all_intervals _ (fun i hi => mu_not_in_interval_above_exp hi (by rw [← hj]; exact hμ))
  have hlo := weight_function_bounded_sieve_disjointness_and_threshold_equivalence (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ)
  have h_pair_relation := weight_function_bounded_sieve_disjointness_and_threshold_equivalence (2 ^ h) a (sieve_sum_expression m k wd (r α) μ 0 / six_log_four_b_plus_one (m_div_four_minus_one m))
  have hs : (weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (clamped_linear_ramp (2 ^ h) a (sieve_sum_expression m k wd (r α) μ 0 / six_log_four_b_plus_one (m_div_four_minus_one m)) +
        clamped_linear_ramp (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ)) := by
    unfold weight_function_def_additive_combinatorics_sieve
    rw [at_zero_dim, if_pos rfl, h_theta_in_set, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ h_pair_relation.1]
  rw [hs]
  by_cases h_measure_univ_ne_zero : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := exists_interval_containing_mu (h_beta_eq.trans hμ) h_measure_univ_ne_zero
    have h_one_le_pow_13 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact mu_not_in_interval_above_exp hc (by rw [← hj]; exact hμ) hmem
    have htop := upper_bound_scaled_depth_weight_intervals hR hT α.isLt h_one_le_pow_13
    have i0_lt_exp_map : i₀ < exponential_map_definition α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < threshold_time (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold threshold_time
      omega
    rw [in_interval_case _ hmem hi₀, coefficient_high_range hT α.isLt h_one_le_pow_13 i0_lt_exp_map htop, if_pos hpos,
      if_pos h_measure_univ_ne_zero, NNReal.coe_one]
    have e1 : clamped_linear_ramp (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ) ≤
        min 1 (clamped_linear_ramp (2 ^ h) a (sieve_sum_expression m k wd (r α) μ 0 / six_log_four_b_plus_one (m_div_four_minus_one m)) +
          clamped_linear_ramp (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [h_pair_relation.1])
    have e2 := min_le_left (1 : ℝ) (clamped_linear_ramp (2 ^ h) a (sieve_sum_expression m k wd (r α) μ 0 / six_log_four_b_plus_one (m_div_four_minus_one m)) +
          clamped_linear_ramp (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ))
    nlinarith
  · push Not at h_measure_univ_ne_zero
    rw [outside_all_intervals _ (fun i hi => mu_not_in_interval_above_exp hi h_measure_univ_ne_zero), if_neg (not_le.mpr h_measure_univ_ne_zero),
      count_vanishes_below_threshold hT α.isLt h_measure_univ_ne_zero 0, zero_div, at_zero_scaled_depth_weight_intervals, zero_add, min_eq_right hlo.2]
    simp

theorem approximation_error_bound_d_positive_large_mu (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA exponential_map_definition) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA exponential_map_definition)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.beta_times_exponential L < μ) :
    ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a d μ : ℝ) -
        ((make_tile hT α a α.isLt).truncated_indicator_sum (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < count_above_threshold_depth_threshold_counting (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < count_above_threshold_depth_threshold_counting (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.pairing_map i).indicator 1 μ *
          ((if d < count_above_threshold_depth_threshold_counting (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < count_above_threshold_depth_threshold_counting (m_div_four_minus_one m) (scaled_depth_param (m_div_four_minus_one m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have hr := hT.mem_projective_bounded_iff α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.beta_pos_x
  have hti := hT.tiles α α.isLt
  have hj : g.beta_times_exponential L = g.β * Real.exp (L * g.η) := rfl
  have h_beta_eq : g.β < g.beta_times_exponential L := by
    have hL : (0 : ℝ) < L := by have := hT.L_pos; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.h_eta_pos_4
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have sym_implies := positive_for_large_m hm
  have hB := m_div_four_minus_one_at_least_two hm
  have moller_character_formula : d ≠ 0 := by omega
  have hj0 : 0 < g.beta_times_exponential L := hβ.trans h_beta_eq
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 h_wd_eq
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have h_theta_in_set : (make_tile hT α a α.isLt).truncated_indicator_sum L d μ = 0 :=
    outside_all_intervals _ (fun i hi => mu_not_in_interval_above_exp hi (by rw [← hj]; exact hμ))
  have hW := sieve_sum_equals_rescaled_under_conditions (m := m) (k := k) h_wd_eq hr0 hr.2 hR.size_bound_3 hμ.le d
  have h_pair_relation := weight_function_bounded_sieve_disjointness_and_threshold_equivalence (2 ^ h) a (weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d / six_log_four_b_plus_one (m_div_four_minus_one m))
  have hs : (weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a d μ : ℝ) =
      clamped_linear_ramp (2 ^ h) a (weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d / six_log_four_b_plus_one (m_div_four_minus_one m)) := by
    unfold weight_function_def_additive_combinatorics_sieve
    rw [at_zero_dim, if_neg moller_character_formula, h_theta_in_set, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr h_pair_relation.2), Real.coe_toNNReal _ h_pair_relation.1]
  rw [hs]
  by_cases h_measure_univ_ne_zero : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := exists_interval_containing_mu (h_beta_eq.trans hμ) h_measure_univ_ne_zero
    have h_one_le_pow_13 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact mu_not_in_interval_above_exp hc (by rw [← hj]; exact hμ) hmem
    have htop := upper_bound_scaled_depth_weight_intervals hR hT α.isLt h_one_le_pow_13
    have i0_lt_exp_map : i₀ < exponential_map_definition α := lt_of_lt_of_le hi₀ hti.2.1
    rw [in_interval_case _ hmem hi₀, coefficient_high_range hT α.isLt h_one_le_pow_13 i0_lt_exp_map htop, if_pos h_measure_univ_ne_zero, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨h_one_le_pow_13, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (g_fiber_injective h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have beta_exp_pos : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := scaled_depth_param_nonneg hm (2 ^ h) a
    have hc1 := scaled_depth_param_nonneg hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := monotone_in_last_arg hm (2 ^ h) a
    have nonvanishing_product_lambda_action_and_filtration := threshold_equivalence hB hc0 hy hd
    have ring_of_integers_equiv_primitive_recursive_computability := threshold_equivalence hB hc1 hy hd
    have inverse_complexity_factor := threshold_equivalence hB hc1 hyi hd
    have h_dist_truncate := threshold_equivalence hB hc1 beta_exp_pos hd
    have eL := equiv_scaled_depth_weight_intervals (B := m_div_four_minus_one m) (c := scaled_depth_param (m_div_four_minus_one m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have omega1_relation : weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d ≤
        weighted_log_sum_definition (m_div_four_minus_one m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      antitone_in_mu_at_index _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : weighted_log_sum_definition (m_div_four_minus_one m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d :=
      antitone_in_mu_at_index _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : scaled_depth_param (m_div_four_minus_one m) (2 ^ h) ((a : ℕ) + 1) < weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have h_size_bound_5 := lt_of_lt_of_le hQ omega1_relation
      rw [if_pos (eL.mpr (inverse_complexity_factor.mpr h_size_bound_5)), if_pos (inverse_complexity_factor.mpr h_size_bound_5), if_pos (nonvanishing_product_lambda_action_and_filtration.mpr hP), if_pos (ring_of_integers_equiv_primitive_recursive_computability.mpr hQ),
        above_threshold hA sym_implies hQ.le]
      split_ifs <;> norm_num
    · have h_not_scaled_depth : ¬ scaled_depth_param (m_div_four_minus_one m) (2 ^ h) ((a : ℕ) + 1) <
          weighted_log_sum_definition (m_div_four_minus_one m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt ring_of_integers_equiv_primitive_recursive_computability.mp hQ), if_neg (mt h_dist_truncate.mp h_not_scaled_depth)]
      by_cases h_size_bound_5 : scaled_depth_param (m_div_four_minus_one m) (2 ^ h) ((a : ℕ) + 1) <
          weighted_log_sum_definition (m_div_four_minus_one m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (inverse_complexity_factor.mpr h_size_bound_5)), if_pos (inverse_complexity_factor.mpr h_size_bound_5)]
        by_cases hP : scaled_depth_param (m_div_four_minus_one m) (2 ^ h) a < weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d
        · rw [if_pos (nonvanishing_product_lambda_action_and_filtration.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [h_pair_relation.1, h_pair_relation.2]
        · rw [if_neg (mt nonvanishing_product_lambda_action_and_filtration.mp hP), below_threshold hA sym_implies (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => h_size_bound_5 (inverse_complexity_factor.mp (eL.mp h'))), if_neg (mt inverse_complexity_factor.mp h_size_bound_5)]
        by_cases hP : scaled_depth_param (m_div_four_minus_one m) (2 ^ h) a < weighted_log_sum_definition (m_div_four_minus_one m) (μ / (r α * wd)) d
        · rw [if_pos (nonvanishing_product_lambda_action_and_filtration.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [h_pair_relation.1, h_pair_relation.2]
        · rw [if_neg (mt nonvanishing_product_lambda_action_and_filtration.mp hP), below_threshold hA sym_implies (not_lt.mp hP)]
          simp
  · push Not at h_measure_univ_ne_zero
    rw [outside_all_intervals _ (fun i hi => mu_not_in_interval_above_exp hi h_measure_univ_ne_zero), if_neg (not_le.mpr h_measure_univ_ne_zero),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, count_vanishes_below_threshold hT α.isLt h_measure_univ_ne_zero d, zero_div, at_zero_scaled_depth_weight_intervals]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (mu_not_in_interval_above_exp (Finset.mem_Ico.mp hi).2 h_measure_univ_ne_zero), zero_mul]

end

end additive_combinatorics_sieve
