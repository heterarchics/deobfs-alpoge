import Proofs.siegel_lemma_data_setup

open scoped NNReal
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

private lemma bin_entropy_upper_bound_multivariate_polynomial_homogeneous {q : ℝ} (integral_valued_implies_bounded_denominator : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have h_deriv_ne_zero : 0 < 1 - q := sub_pos.2 integral_valued_implies_bounded_denominator
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 h_deriv_ne_zero)) h_deriv_ne_zero.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ h_deriv_ne_zero.ne']; ring
  rw [Real.binEntropy]
  linarith

def sieve_property_statement : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n)
  (b C : ℕ) (J t : ℝ), structure_main_hypotheses_multivariate_polynomial_homogeneous S b J t → growth_conditions n b C S.degree_bound_formula_smooth_frame_approximation_height_bounds J t →
  S.alpha_real_definition ≤ 5 * J ^ 5 ∧ S.beta_real_definition ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.def_lambda_bound p ≤ S.lam / t ^ 6

theorem sieve_property_proof_trivial : sieve_property_statement := by
  intro A d n S b C J t hS hL
  have left_kernel_of_one_minus_eps : (20 : ℝ) ≤ J := hL.j_lower_bound_2
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.growth_bound.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have h_t_pow_le_j_2 : t ^ 500 ≤ J := by
    have hb := hL.b_lower_bound
    exact (pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)).trans hL.h_growth_bound_4
  have height_of_pair_u_one : t ^ 2 ≤ J := (pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)).trans h_t_pow_le_j_2
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have h_pos_weight : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one]; norm_num
  have lattice_approx_bound : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one]; norm_num
  have j_power_eq_inv_w_pow : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one, ← Real.rpow_neg j_squared_eq_neg_one]; norm_num
  have cubic_bound : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one, ← Real.rpow_neg j_squared_eq_neg_one]; norm_num
  have hR : (S.sum_abs_finset : ℝ) ≤ w ^ 6 := by
    rw [hS.sum_abs_finset, ← lattice_approx_bound]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have valuation_compat : (S.sum_abs_finset : ℝ) ^ 2 ≤ J :=
      calc (S.sum_abs_finset : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_pos_weight
    have hc : S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2 ≤ t ^ 2 * (S.sum_abs_finset : ℝ) ^ 2 := by
            gcongr; exact hS.degree_bound_formula_smooth_frame_approximation_height_bounds
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [siegel_lemma_data_multivariate_polynomial_homogeneous.alpha_real_definition, hS.eval_with_offset, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.degree_bound_formula_smooth_frame_approximation_height_bounds * (S.sum_abs_finset : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg j_squared_eq_neg_one 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [siegel_lemma_data_multivariate_polynomial_homogeneous.beta_real_definition, hS.η, j_power_eq_inv_w_pow, ← h_pos_weight]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.sum_abs_finset : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [cubic_bound] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ height_eq_one_when_in_ring (by norm_num)).trans h_t_pow_le_j_2
          _ = (w ^ 8) ^ 3 := by rw [← h_pos_weight]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have j_inv_cubed_eq : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) height_eq_one_when_in_ring]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have zero_character_bounded_denominator : 0 < q := by positivity
    have norm_inv_two_rat_le_one : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have h_extra_14 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← h_pos_weight]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans norm_inv_two_rat_le_one⟩ ⟨zero_character_bounded_denominator.le, norm_inv_two_rat_le_one⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := bin_entropy_upper_bound_multivariate_polynomial_homogeneous (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) h_extra_14).trans hL.log2_le_level
    have hsum : Real.binEntropy p + p * (n * S.homog_poly_degree) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.homog_poly_degree]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have alternative_bound_from_bundle_holds : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.growth_bound.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left alternative_bound_from_bundle_holds zero_character_bounded_denominator.le]
    rw [siegel_lemma_data_multivariate_polynomial_homogeneous.def_lambda_bound]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.homog_poly_degree))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end multivariate_polynomial_homogeneous
