module
public import Proofs.torsion_bound_weierstrass
public import Proofs.langlands_t_sequence_bounds
public import Proofs.valuation_height_properties
public import Proofs.faltings_analytic_contradiction

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField Real Module

theorem weierstrass_curve_large_prime_contradiction (h_extra_41 : j_invariant_height_bound_j_invariant_torsion) (h_extra_63 : discriminant_log_bound_j_invariant_torsion)
    (h_3 : height_bound_under_conditions_valuation_height_bounds_5_3) (component_weight_3 : height_lower_bound_from_upper_valuation_height_bounds_5_3) (h_intro_var_36 : prime_polynomial_bound_in_height (10 ^ 700) 120)
    (h_contradiction_2 : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → supersingular_reduction_condition W p →
        ¬ galois_equivariant_torsion_embedding W p ∧ j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + 80)
    {A B : ℕ → ℕ} (w_monotone : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ cone_small_valuation d (1 / 6) (A d))
    (hB : add_order_bound_j_invariant_torsion B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : good_reduction_condition_j_invariant_torsion V p) (hp : p.Prime) (h_log_le_linear : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, h_span_insert, -, h_remainder_15⟩ := id hV
  have h_finrank_pos : 1 ≤ finrank ℚ K := Module.finrank_pos
  have moller_column_decomposition : 1 ≤ d := le_trans h_finrank_pos h_log_le_linear
  have hA1 := (hA d).1
  have h_bounded_dep_13 : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ moller_column_decomposition
  have ten_pow_le_a : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ h_bounded_dep_13) hA1
  have h_num_ne_zero : 0 < A d := lt_of_lt_of_le (by norm_num) ten_pow_le_a
  have a_pow_n_minus_one_bound : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ h_num_ne_zero (by norm_num)
  have h_p_lower : 10 ^ 30 < p := by omega
  have p_ge_five : 5 ≤ p := by omega
  have h_p_lt_1000 : 1000 ≤ p := by omega
  have h_sq_le_p : 288 ^ 2 ≤ p := by omega
  have ten_pow_le_p : 10 ^ 40 ≤ p := by
    have h_div_le_self : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left ten_pow_le_a 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have w_nonneg_product : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have h_not_in_ball : 1000 * B (60 * d ^ 2) < p := by omega
  have d_ge_one : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_twenty_over_r_lt_a : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have h_lower_bound_5 : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast ten_pow_le_a
  have h_second_3 : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, h_log_nonneg_7, -, h_det_norm_lower_bound⟩ := prime_growth_bounds d_ge_one h_twenty_over_r_lt_a h_second_3
  have h_log_nonneg_14 : 0 ≤ log (p : ℝ) := le_trans zero_le_one h_log_nonneg_7
  obtain ⟨second_component_2, degree_bound_eq_3⟩ := h_contradiction_2 K V p hΔ hp p_ge_five h_remainder_15
  have h_diff_det_hyp := h_extra_41 B hB K V p d hV hp h_log_le_linear ten_pow_le_p w_nonneg_product h_not_in_ball
  have hh : 0 ≤ ht (j_invariant_variant V) := ht_nonneg_height_degree_bounds_3 _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have r_nonneg : 0 ≤ log (radical_diophantine_approximation_height_bounds (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < radical_diophantine_approximation_height_bounds (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have h_finrank_ge_one : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast h_finrank_pos
  have finrank_le_d : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast h_log_le_linear
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (radical_diophantine_approximation_height_bounds (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (h_extra_63 K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right finrank_le_d r_nonneg
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) finrank_le_d 2)
        (log_le_log (by linarith) finrank_le_d) (log_nonneg h_finrank_ge_one) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : height_bound_condition_valuation_height_bounds_5 K (7 / 6) c := by
    have h := number_field_bound_instance (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have h_j_bound_5 := h_3 K V σ p 288 hΔ (h_span_insert σ) hp h_p_lt_1000 (by norm_num) h_sq_le_p second_component_2
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have depth_bound_hypothesis : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have h_ineq_72 : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_lower_bound_5 2)
    have pade_approx_main : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ h_log_nonneg_7 (by norm_num)
    have complexification_tensor_lift : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ h_log_nonneg_7
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have mul_le_right_3 := mul_le_mul_of_nonneg_right h_ineq_72 hX
    nlinarith
  have j_invariant_result := component_weight_3 K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (j_invariant_variant V) p hp depth_bound_hypothesis
    (by rw [hceil]; exact h_j_bound_5)
  have h_log_height_sum : ht (j_invariant_variant V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at j_invariant_result
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast w_monotone h_log_le_linear
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (j_invariant_variant V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := j_invariant_result
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (j_invariant_variant V)) ^ 120 := by
    have h := h_intro_var_36 K V p hΔ h_span_insert hp h_remainder_15
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact analytic_contradiction (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) d_ge_one h_twenty_over_r_lt_a h_second_3 hh h_log_height_sum
    hdisc h_diff_det_hyp degree_bound_eq_3 himage

end valuation_height_bounds_4.entropy_structure
