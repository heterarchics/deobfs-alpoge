module
public import Proofs.ratio_term_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace ratio_term_properties

theorem index_range_and_property (hN : large_params_struct h η β r k₀) {k : ℤ} (hk : exponential_in_beta_band h η β k) :
    (0 ≤ k ∧ k < log_two_over_eta_ceil η) ∧ sieve_construction_estimates.exp_approximation_condition η β k := by
  have hh := hN.h_pos; have hη := hN.h_eta_pos_4; have hβ := hN.beta_pos_x; have hβ' := hN.beta_bound_4
  obtain ⟨h1, h2⟩ := hk
  unfold scaled_height at h1 h2
  unfold exponential_scale at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold log_two_over_eta_ceil
    rw [Int.lt_ceil]
    linarith

theorem complement_index_upper_bound (hN : large_params_struct h η β r k₀) {k : ℤ} (hk : ¬exponential_in_beta_band h η β k) {l : ℕ} {b : ℝ} (corollary_Q : 0 ≤ b)
    (hb1 : b ≤ 1) : calculate_ratio_term h β r b (r * b) l (exponential_scale h η k) ≤ fractional_weight β r := by
  have hh := hN.h_pos; have hr := hN.h_r_ge_one_2; have hβ := hN.beta_pos_x; have hβ' := hN.beta_bound_4
  have hη := hN.h_eta_pos_4; have eta_bound := hN.eta_bound_7
  have ha := positive_ratio_term_properties_2 hh
  have hρ := positive_ratio_term_properties_3 (β := β) hr
  have hD : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have r_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_size_bound_5 : 60 * (r : ℝ) ≤ β * ceiling_step_count β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold ceiling_step_count
    linarith
  have hab : scaled_height h * b ≤ scaled_height h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (scaled_height h * b) (exponential_scale h η k)
  have exponential_inverse_for_level_two := min_le_right (scaled_height h * b) (exponential_scale h η k)
  have p_j_eq_two_false : 6 * min (scaled_height h * b) (exponential_scale h η k) - 2 * exponential_scale h η k ≤ 4 * scaled_height h - 2 * scaled_height h * β := by
    unfold exponential_in_beta_band at hk
    rcases not_and_or.1 hk with ideal_restriction_norm_bound | h_pow_bound_20
    · push_neg at ideal_restriction_norm_bound
      have exp_nilpotent_intertiner : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : exponential_scale h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold exponential_scale
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left exp_nilpotent_intertiner (mul_pos hh (Real.exp_pos _)).le
      have d_pow_ineq : h * Real.exp (k * η) * (1 + 2 * η) ≤ scaled_height h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right ideal_restriction_norm_bound.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left eta_bound ha.le
      have e2 : 0 ≤ scaled_height h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at h_pow_bound_20
      linarith
  have v_le_bound_expr : 3 * scaled_height h * b + max 0 (6 * min (scaled_height h * b) (exponential_scale h η k) - 3 * scaled_height h * b - 2 * exponential_scale h η k) ≤
      4 * scaled_height h - 2 * scaled_height h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (scaled_height h * b) (exponential_scale h η k) - 3 * scaled_height h * b - 2 * exponential_scale h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have valuation_subring_integral := le_max_left (0 : ℝ) (6 * min (scaled_height h * b) (exponential_scale h η k) - 3 * scaled_height h * b - 2 * exponential_scale h η k)
  unfold calculate_ratio_term fractional_weight
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (scaled_height h * b) (exponential_scale h η k) - 3 * scaled_height h * b - 2 * exponential_scale h η k) = T at v_le_bound_expr valuation_subring_integral ⊢
  have e1 : T * ((ceiling_step_count β r : ℝ) / 2 - l) ≤ T * ((ceiling_step_count β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) valuation_subring_integral
  have e2 : (ceiling_step_count β r : ℝ) / 2 * (3 * scaled_height h * b + T) ≤ (ceiling_step_count β r : ℝ) / 2 * (4 * scaled_height h - 2 * scaled_height h * β) :=
    mul_le_mul_of_nonneg_left v_le_bound_expr (by linarith)
  have eval_rename_sum_inr_eq_aeval_map : scaled_height h * r * b ≤ scaled_height h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have bounded_rational_projection_from_linear_map : scaled_height h * (60 * r) ≤ scaled_height h * (β * ceiling_step_count β r) := mul_le_mul_of_nonneg_left h_size_bound_5 ha.le
  have bounded_height_and_index_main_implication : 0 ≤ scaled_height h * β * ceiling_step_count β r := mul_nonneg (mul_nonneg ha.le hβ.le) r_nonneg
  have hN' : 3 * scaled_height h * (r * b + ceiling_step_count β r * b / 2) + T * ((ceiling_step_count β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * ceiling_step_count β r * scaled_height h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * total_step_count β r)]

theorem nnreal_ratio_le_one (hN : large_params_struct h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r)) ≤ 1 := by
  have hρ := positive_ratio_term_properties_3 (β := β) hN.h_r_ge_one_2
  have h_factorization_3 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have r_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have beta_norm_bound := mul_nonneg hN.beta_pos_x.le r_nonneg
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [h_factorization_3]; linarith))
    _ = 1 := Real.toNNReal_one

theorem ratio_le (hN : large_params_struct h η β r k₀) :
    (2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r) ≤ fractional_weight β r := by
  have beta_norm_bound := mul_nonneg hN.beta_pos_x.le (Nat.cast_nonneg (α := ℝ) (ceiling_step_count β r))
  unfold fractional_weight
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem indexed_property_holds (hN : large_params_struct h η β r k₀) (i : ℕ) : (sieve_construction_estimates.op_a r η k₀ i).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.h_r_ge_one_2; omega)
  have hE : (0 : ℤ) ≤ log_two_over_eta_ceil η := by
    unfold log_two_over_eta_ceil
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.h_eta_pos_4.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [sieve_construction_estimates.op_a, sieve_construction_estimates.linear_decay_profile]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [sieve_construction_estimates.op_a, sieve_construction_estimates.linear_decay_profile]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have iterated_ratio_eq_g : (r : ℝ) ≤ j := by exact_mod_cast hj
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [sieve_construction_estimates.op_a, sieve_construction_estimates.linear_decay_profile]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [sieve_construction_estimates.op_a] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with h1 h2 h3
    all_goals first
      | exact absurd rfl kernel_nonzero_2
      | exact ⟨le_trans hN.k_nonpositive h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem sum_identity_linear (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (ceiling_step_count β r + 1), calculate_ratio_term h β r b (r * b) l μ =
      ∑ l : Fin (ceiling_step_count β r + 1), ((ceiling_step_count β r : ℝ) - (l : ℕ) + r) / total_step_count β r * b := by
  have ha := (positive_ratio_term_properties_2 hh).ne'
  have hρ := (positive_ratio_term_properties_3 (β := β) hr).ne'
  have hs : ∑ l : Fin (ceiling_step_count β r + 1), ((ceiling_step_count β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (ceiling_step_count β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (ceiling_step_count β r + 1)
    have hG' : (∑ l : Fin (ceiling_step_count β r + 1), ((l : ℕ) : ℝ)) * 2 = ((ceiling_step_count β r : ℝ) + 1) * ceiling_step_count β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [calculate_ratio_term]
  generalize max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (ceiling_step_count β r + 1),
        (T / (3 * scaled_height h * total_step_count β r) - b / total_step_count β r) * ((ceiling_step_count β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end ratio_term_properties

end spectral_character_approximation.main_sieve_estimate

