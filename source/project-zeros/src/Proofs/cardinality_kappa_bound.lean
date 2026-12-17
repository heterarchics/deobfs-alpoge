module
public import Proofs.sieve_weighted_measure
public import Proofs.zmod_sieve_equidistribution
public import Proofs.residue_sieve_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution.cardinality_sqrt_bound

open additive_combinatorics_sieve

theorem sum_integral_inequality {A C₀ extend_graph_with_multiplicities C c m κ : ℕ} (hC : C = 2 * (A + C₀ + extend_graph_with_multiplicities + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : sieve_parameter_context} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((extend_graph_with_multiplicities : ℝ) * (m : ℝ) ^ 3 * √ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 7) *
        √(Fintype.card (spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m) : ℝ) + 2 * zmod_equidistribution_main.sieve_decay_power sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_log_height_nonneg_4 : (0 : ℝ) < Θ ^ A := pow_pos h_cast_nonneg_4 _
  have h_r_bound_le_qy : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ h_defect_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos h_cast_nonneg_4 _) h_scaled_bound_le_threshold
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) h_scaled_bound_le_threshold
  have logHeight_nat_bound : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ h_defect_lower_bound
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ extend_graph_with_multiplicities * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul h_cast_nonneg_4.le]
    rw [show (-(((2 * (A + C₀ + extend_graph_with_multiplicities + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + extend_graph_with_multiplicities + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have h_sum_bound_3 : ∀ j ≤ 7, zmod_equidistribution_main.sieve_decay_power sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold zmod_equidistribution_main.sieve_decay_power
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have valuation_compat_3 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have h_fact_dvd : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le analytic_approx
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_cast_nonneg_4 _) h_scaled_bound_le_threshold (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
          congr 1
          ring
  have h_e_eq_zero : ∀ j, 0 ≤ zmod_equidistribution_main.sieve_decay_power sc j := fun j => Real.rpow_nonneg valuation_subring_integral.le _
  have hcard : (Fintype.card (spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [spectral_character_approximation.pairing_pattern_structure.index_type_sieve_approximation_main_theorems, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have r_nonneg : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_cast_nonneg_4.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with h_k_def_2
  set R := √((m : ℝ) + 1) with r_def
  set bounded_height_and_index_main_implication := zmod_equidistribution_main.sieve_decay_power sc 5
  set nonzero_weight_existence_main_implication_chains_2 := zmod_equidistribution_main.sieve_decay_power sc 6
  set h_weight := zmod_equidistribution_main.sieve_decay_power sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with h_e_def_3
  have h_e_sq_le_iterate : bounded_height_and_index_main_implication ≤ E := h_sum_bound_3 5 (by norm_num)
  have h_approx_bound_15 : nonzero_weight_existence_main_implication_chains_2 ≤ E := h_sum_bound_3 6 (by norm_num)
  have w_pos_seven : h_weight ≤ E := h_sum_bound_3 7 (by norm_num)
  have he : bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight ≤ 3 * E := by linarith
  have approx_const_exp_bound : 0 ≤ nonzero_weight_existence_main_implication_chains_2 := h_e_eq_zero 6
  have h_split_degree_zero : 0 ≤ E := by positivity
  have h_component_5 : (C₀ : ℝ) * extend_graph_with_multiplicities * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ extend_graph_with_multiplicities * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := logHeight_nat_bound C₀
    have := logHeight_nat_bound extend_graph_with_multiplicities
    gcongr
  have h_theta_eq_2 : Θ ^ C₀ * Θ ^ extend_graph_with_multiplicities * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have rank_sum_bound : (C₀ : ℝ) * (bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := logHeight_nat_bound C₀
    have h5 : 0 ≤ bounded_height_and_index_main_implication := h_e_eq_zero 5
    have h7 : 0 ≤ h_weight := h_e_eq_zero 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR r_nonneg hb
  have hsum : (C₀ : ℝ) * (extend_graph_with_multiplicities * (m : ℝ) ^ 3 * √ε + bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight) * R + 2 * nonzero_weight_existence_main_implication_chains_2 ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (extend_graph_with_multiplicities * (m : ℝ) ^ 3 * √ε + bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight) * R =
        (C₀ : ℝ) * extend_graph_with_multiplicities * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight) * R := by ring
    have eval_sum_result : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
      have reduction_coordinate_height_dichotomy : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
      have h_lower_bound_l : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have log_height_nonneg : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [h_e_def_3]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left eval_sum_result log_height_nonneg.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have v_le_bound_expr : (C₀ : ℝ) * (extend_graph_with_multiplicities * (m : ℝ) ^ 3 * √ε + bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight) * (K * R) + 2 * nonzero_weight_existence_main_implication_chains_2 ≤
      ((C₀ : ℝ) * (extend_graph_with_multiplicities * (m : ℝ) ^ 3 * √ε + bounded_height_and_index_main_implication + bounded_height_and_index_main_implication + h_weight) * R + 2 * nonzero_weight_existence_main_implication_chains_2) * K := by
    nlinarith [mul_nonneg approx_const_exp_bound (sub_nonneg.2 hK1)]
  calc _ ≤ _ := v_le_bound_expr
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution.cardinality_sqrt_bound

end
