module

public import Proofs.spectral_approximation_main
public import Proofs.ball_truncation_lattice
public import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace spectral_character_approximation.main_estimate_at_sqrt_T
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_estimate_at_sqrt_T_2 (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Γ : Type} {Y : product_finite_type → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H Y ≤ T ^ (1 / 4 : ℝ)) : approximable_within_error w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (kernel_quotient_path_construction w.W Y) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr valuation_subring_integral
  have h_18 : (a : ℝ) ^ 2 = T := Real.sq_sqrt valuation_subring_integral.le
  refine ⟨(kernel_quotient_path_construction w.W Y).is_rat_trunc a, trunc_satisfies_truncation_predicate a _, ?_⟩
  have hd := subgaussian_moment_bound.trunc_dist_sq_bound (satisfies_probabilistic_independence_bounds_6 (W := w.W) hY) (le_refl (norm_from_origin (kernel_quotient_path_construction w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : norm_from_origin (kernel_quotient_path_construction w.W Y) ^ 2 = entropy_decomposition_determinant.probabilistic_independence_bounds.H Y := norm_sq_W_eq_H hY
  rw [h_18, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have eta_in_interval : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_pow_le_pow_56 : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [eta_in_interval]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with boolean_component_weight
  have cons_le_sum_pairs : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have h_v_le : v ≤ 1 / 100 := by
    rw [boolean_component_weight, one_div]
    exact inv_anti₀ (by norm_num) h_pow_le_pow_56
  have h_alg_indep_apply : 0 ≤ entropy_decomposition_determinant.probabilistic_independence_bounds.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * entropy_decomposition_determinant.probabilistic_independence_bounds.H Y / T with hq
  have zero_character_bounded_denominator : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← eta_in_interval, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have pm_nonzero : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ zero_character_bounded_denominator hqv 20
  have hsq : dist (kernel_quotient_path_construction w.W Y) ((kernel_quotient_path_construction w.W Y).is_rat_trunc a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have h_moller_condition : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← eta_in_interval, boolean_component_weight]
      ring
    have log_bound_8 : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← eta_in_interval]; exact mul_le_mul_of_nonneg_left pm_nonzero (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [h_moller_condition]
    calc dist (kernel_quotient_path_construction w.W Y) ((kernel_quotient_path_construction w.W Y).is_rat_trunc a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := log_bound_8
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end spectral_character_approximation.main_estimate_at_sqrt_T

end
