module
public import Proofs.sieve_parameter_constraints
public import Proofs.additive_combinatorics_sieve_16
public import Proofs.eigenvalue_sieve_counting
public import Proofs.measurable_interval_indicators
public import Proofs.smoothed_kernel_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve

open additive_combinatorics_sieve.CoefficientData additive_combinatorics_sieve.geometric_sum_coefficient_bounds

def weight_function_def_additive_combinatorics_sieve {g : Parameters} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (weighted_avg_fn : ℝ → ℝ) (t : flat_sequence g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((orbit_set_def A a (sieve_sum_expression m k wd r μ d / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal +
    zero_or_gamma_selector (fun ν => (orbit_set_def A (A - 1 - α) (weighted_avg_fn ν)).toNNReal) d μ + t.truncated_indicator_sum L d μ)

theorem weight_function_measurable (g : Parameters) (L m : ℕ) (ℓ wd : ℝ) : Measurable (lower_test_function g L m ℓ wd) :=
  kernel_measurable _ _ _ _ _ _

theorem bound_additive_combinatorics_sieve {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : bump_function_properties_additive_combinatorics_sieve (1 / 20) (def_additive_combinatorics_sieve_2 (200 * ℓ) (1 / 20)) :=
  property_of_composition (by norm_num) (by norm_num) (by linarith)

theorem inverse_m_pow40_bound {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have house_pow_le_pow_house : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) house_pow_le_pow_house

theorem weight_function_range {g : Parameters} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ lower_test_function g L m ℓ wd μ ∧ lower_test_function g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := inverse_m_pow40_bound hm
  unfold lower_test_function base_test_function weighted_average_with_threshold
  split_ifs
  · exact Set.mem_Icc.mp (smoothed_sum_in_unit_interval (bound_additive_combinatorics_sieve hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem weight_function_vanishes {g : Parameters} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (h_wd_eq : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : lower_test_function g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := inverse_m_pow40_bound hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 h_wd_eq
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.beta_times_exponential L / 2 := by
    unfold Parameters.beta_times_exponential Parameters.exponential_eta
    have := g.beta_pos_x
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have m_pow40_pos : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have sieve_nonzero_cond : Real.log (μ / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have nonvanishing_log_representation : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have linear_le_tower := Real.log_two_gt_d9
  have H_product_rule := mul_lt_mul_of_pos_right (lt_trans linear_le_tower nonvanishing_log_representation) hP
  have hρ : (ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold ceil_eta_over_h
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold lower_test_function base_test_function weighted_average_with_threshold def_additive_combinatorics_sieve_3
  rw [if_pos hμ0]
  refine smoothed_sum_vanishes_far (bound_additive_combinatorics_sieve hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have height_of_pair_u_one := (Set.mem_Ico.mp ht).2
  have hfl : ((ceil_eta_over_h (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, sieve_nonzero_cond]
    push_cast
    linarith
  have bound_add_diophantine_approximation_bounds_7 := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.beta_times_exponential L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at bound_add_diophantine_approximation_bounds_7
  omega

theorem parameter_constraints_structure_additive_combinatorics_sieve.log_bound_under_hypothesis {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.beta_times_exponential L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.ell_lower_bound_2
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.s_lower_bound_2
  have coord_i_le_k_sq : 1 ≤ g.exponential_eta L := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 coord_i_le_k_sq)) hR.eta_power_le_beta
  have hj : 1 ≤ g.beta_times_exponential L := one_le_mul_of_one_le_of_one_le hβ coord_i_le_k_sq
  have h_wd_eq : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.h_eta_bound_5
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) h_wd_eq
  have analytic_at_m : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.beta_times_exponential L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) analytic_at_m)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.h_bound_5) hR.log_g_le_l
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.kappa_lower_bound; omega)) hR.power_bound_3
  linarith

theorem min_one_closed_under_triple {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b)
    (hc : decreasing_truncated_sequence_prop n c) : decreasing_truncated_sequence_prop n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ}

theorem bounded_by_one_additive_combinatorics_sieve_3 (m A k : ℕ) (wd r : ℝ) (weighted_avg_fn : ℝ → ℝ) (t : flat_sequence g L) (α a d : ℕ) (μ : ℝ) :
    weight_function_def_additive_combinatorics_sieve m A k wd r weighted_avg_fn t α a d μ ≤ 1 :=
  min_le_left _ _

theorem satisfies_additive_combinatorics_sieve_3 (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (α a : Fin (2 ^ h)) :
    decreasing_truncated_sequence_prop (2 * m) (weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a) := by
  have hr := hT.mem_ultraproduct_valuation_ring_iff α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := for_scaled_function hT.m_ge hT.positivity_entropy_determinant_bounds hr0 hT.k_pos (2 ^ h) a
  have h2' := for_measurable_composition (2 ^ h) (2 ^ h - 1 - α) (weight_function_measurable g L m ℓ wd)
  have h2 : decreasing_truncated_sequence_prop (2 * m)
      (zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) (2 ^ h - 1 - α) (lower_test_function g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (make_tile hT α a α.isLt).n ≤ 2 * m := by
    rw [construction_n_equals_target hT α.isLt a]
    exact bounded_by_2m hT a a.isLt
  have h3 := flat_sequence.holds_for_large_n (t := make_tile hT α a α.isLt) L hn
  exact min_one_closed_under_triple h1 h2 h3

theorem vanishes_outside_range (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA commuting_subalgebra_def)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.mem_ultraproduct_valuation_ring_iff α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.beta_pos_x
  have coord_i_le_k_sq := hR.exp_bound_2
  have hj : g.beta_times_exponential L = g.β * g.exponential_eta L := rfl
  have j_pos : 0 < g.beta_times_exponential L := by
    rw [hj]
    unfold Parameters.exponential_eta
    positivity
  have beta_exp_bound : g.beta_times_exponential L ≤ wd :=
    le_trans (le_mul_of_one_le_right j_pos.le (one_le_pow₀ hm1)) hR.h_eta_bound_5
  have s_w_lt_one : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_wd_eq.le exponential_inverse_for_level_two
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) h_wd_eq.le)
    nlinarith
  have hX : sieve_sum_expression m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply sieve_sum_vanishes_for_small_mu h_wd_eq hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left exponential_inverse_for_level_two (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.exponential_eta L := mul_le_mul_of_nonneg_left coord_i_le_k_sq hβ.le
          _ ≤ wd := hj ▸ beta_exp_bound
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have g_inverse_lipschitz := mul_le_mul_of_nonneg_right hr.1 h_wd_eq.le
      have eventually_property_c_at_top : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := sieve_sum_bounded_by_rescaled_weighted_log_sum m k h_wd_eq hr0 μ d
      have hw : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by
        exact_mod_cast le_m (by have := hT.m_ge; omega)
      rw [vanishes_above_threshold_depth_threshold_counting ?_ d] at h0
      · exact le_antisymm h0 (sieve_sum_expression_nonneg _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 h_wd_eq)]
        have : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 h_wd_eq.le) (by positivity) (by positivity)
        nlinarith
  have hY : zero_or_gamma_selector (fun ν => (orbit_set_def (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (lower_test_function g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : lower_test_function g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.exponential_eta L := le_trans (by nlinarith) coord_i_le_k_sq
        rw [hj]
        nlinarith
      · exact weight_function_vanishes (by have := hT.m_ge; omega) (by linarith [hR.ell_lower_bound_2]) h_wd_eq (by linarith)
    simp only [zero_or_gamma_selector]
    split_ifs <;> simp [hφ, at_zero_smooth_weight_sieve]
  have one_point_weighted_sum_probabilistic_independence_bounds : (make_tile hT α a α.isLt).truncated_indicator_sum L d μ = 0 := by
    unfold flat_sequence.truncated_indicator_sum
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.eigenvalue_exceeds_beta hmem) (not_lt.mpr hμ)
      · have h1 := g.eigenvalue_upper_bound_exp (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.beta_times_exponential L := rfl
        linarith
    · rfl
  unfold weight_function_def_additive_combinatorics_sieve
  rw [hX, hY, one_point_weighted_sum_probabilistic_independence_bounds]
  simp [at_zero_smooth_weight_sieve]

end

end additive_combinatorics_sieve
