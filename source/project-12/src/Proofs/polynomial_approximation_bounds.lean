import Proofs.smooth_number_sieve_bounds_3
import Proofs.prime_power_smooth_sieve

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.flat_approximation_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem approximation_existence_result : approximation_property_prop := by
  intro A d n W j z hz hz'
  have hB := W.h_growth_conditions
  have e : W.t = Real.log W.J := rfl
  rw [e] at hz
  have h_pow_le_pow_6 : (20 : ℝ) ≤ Real.log W.J := by
    have := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : Real.log W.J ^ 2 = Real.log W.J * Real.log W.J := sq _
  have h_c_le_t := mul_le_mul_of_nonneg_right hB.t_lower_bound.1 (by linarith : (0 : ℝ) ≤ Real.log W.J)
  have hC : (W.C : ℝ) * Real.log W.J ≤ z := by linarith
  have j_squared_eq_neg_one : (0 : ℝ) ≤ W.J := by linarith [hB.U36_one_plus_U_bound]
  have norm_nonneg_z : 0 ≤ z := by nlinarith
  exact W.good_set_exists.existence_of_good_approximation_growth_sequence_moments W.hA j hC hz' (probabilistic_independence_bounds.satisfies_probabilistic_independence_bounds_5 j_squared_eq_neg_one norm_nonneg_z 0)

theorem power_bound_le_j {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have pow_k_eq_16 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem sum_bound_with_eta {J t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < inverse_log_squared J ∧ inverse_log_squared J < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ probabilistic_independence_bounds.hi_embedding (inverse_log_squared J) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ node_ceil_bound J Λ ∧ node_ceil_bound J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨h_cc_nonzero, eta_le_one_2⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ probabilistic_independence_bounds.lo (inverse_log_squared J) l ∧ probabilistic_independence_bounds.lo (inverse_log_squared J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold probabilistic_independence_bounds.hi_embedding at h1
    unfold probabilistic_independence_bounds.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have h_wd_eq : 0 ≤ probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J) ∧ probabilistic_independence_bounds.eval_option_pl_u (inverse_log_squared J) ≤ 1 := by
    unfold probabilistic_independence_bounds.eval_option_pl_u
    have hpos : 0 < 1 - inverse_log_squared J / 4 := by linarith
    have hr1 : 1 ≤ (1 + inverse_log_squared J / 2) / (1 - inverse_log_squared J / 4) := by
      rw [one_le_div hpos]; linarith
    have norm_inv_two_real_le_one : (1 + inverse_log_squared J / 2) / (1 - inverse_log_squared J / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + inverse_log_squared J / 2) / (1 - inverse_log_squared J / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) h_wd_eq.1, ?_⟩
  calc node_ceil_bound J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) h_wd_eq.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem combined_polynomial_bound {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (left_kernel_of_one_minus_eps : 20 ≤ J) (norm_nonneg_z : 0 ≤ z)
    (hz : z ≤ 2 * J) (h_nonneg_expression : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (h_map_algebra : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h_sub_ne_zero : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h_sub_ne_zero
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ h_nonneg_expression (by positivity)
  have ratio_bilinear_derivation_difference := mul_le_mul e2 hz norm_nonneg_z (by positivity)
  have bounded_rational_projection_from_linear_map : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left h_map_algebra (by positivity)
  have bounded_height_and_index_main_implication : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have nonzero_weight_existence_main_implication_chains_2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication) (by positivity)
  have choice_I2_lower_bound : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have choice_alpha_exponential_bound : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have product_le_c_m_sq_both_le_m := mul_le_mul_of_nonneg_right (power_bound_le_j ht hpb (2 * b + 3) (by omega)) j_squared_eq_neg_one
  have product_le_c_m_sq_one_le_cm := mul_le_mul_of_nonneg_right (power_bound_le_j ht hpb (b + 2) (by omega)) j_squared_eq_neg_one
  have product_le_c_m_sq_one_le_cm_sym := power_bound_le_j ht hpb (2 * b + 14) (by omega)
  have h_period_domain_exists : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem inverse_square_bound_smooth_number_sieve_bounds {c J : ℝ} (left_kernel_of_one_minus_eps : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem exponential_over_exp_bound {J z : ℝ} {n p : ℕ} (left_kernel_of_one_minus_eps : 20 ≤ J) (ht : 11 * (n : ℝ) + 20 ≤ Real.log J)
    (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have j_squared_eq_neg_one : 0 < J := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_exp_log_j : Real.exp (Real.log J) = J := Real.exp_log j_squared_eq_neg_one
  have h_find_spec : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have h_ineq_3 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) h_ineq_3 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, h_exp_log_j]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ Real.log J * Real.log J :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem sqrt_expression_bound_smooth_number_sieve_bounds {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have w_lower_bound : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have scaled_product_le_c_m_sq_c_le_one := power_bound_le_j ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have left_kernel_of_one_minus_eps : 1 ≤ J := by linarith
  have h_period_domain_exists : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have term_mftdnc : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [w_lower_bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem ghost_component_equality : hypothesis_implies_approximation_diophantine_sieve_construction := by
  intro three_div_sqrt_t A d n W j z hz hz'
  obtain ⟨y, option_condition, err, ⟨fin, approximation_step_frobenius_approximation_convergence⟩, sl⟩ := three_div_sqrt_t W j z hz hz'
  have hB := W.h_growth_conditions
  have e : W.t = Real.log W.J := rfl
  simp only [flat_approximation_data.three_div_sqrt_t, flat_approximation_data.def_sieve_inequality_chain_bounds_2, flat_approximation_data.def_sieve_inequality_chain_bounds_3, flat_approximation_data.floor_t_pow_b_plus_5, e] at hz hz' ⊢
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t_lower_bound_2 : (20 : ℝ) ≤ Real.log W.J := by linarith [hB.t_lower_bound.2.1]
  have j_squared_eq_neg_one : 0 < W.J := by linarith [hB.U36_one_plus_U_bound]
  have norm_nonneg_z : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ node_ceil_bound W.J W.Λ ∧ node_ceil_bound W.J W.Λ ≤ 2 * Real.log W.J ^ 2 * Real.log W.J ^ (2 * W.b) :=
    sum_bound_with_eta (by linarith) (sieve_in_unit_interval W.good_set_exists.cubic_growth_dominance) W.good_set_exists.mem W.good_set_exists.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.J := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.t_lower_bound.2.1]
  have hH := combined_polynomial_bound t_lower_bound_2 hB.b_lower_bound hB.U36_one_plus_U_bound norm_nonneg_z hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.t_lower_bound.2.2
    hB.t_pow_c_le_j hB.growth_bound_ineq
  have hD := d.depth_nonnegative fin
  have hsum : ∑ P ∈ prime_finset_from_J W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (prime_finset_from_J W.J)]
  have hM2 := inverse_square_bound_smooth_number_sieve_bounds j_squared_eq_neg_one (weighted_prime_count_bound (prime_finset_from_J W.J) err sl.sc9_nonneg (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((prime_finset_from_J W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition).card : ℝ) ≤ option_condition.card := by
    have hsub : ((prime_finset_from_J W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        option_condition := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (prime_finset_from_J W.J).filter fun P => P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P, fin, approximation_step_frobenius_approximation_convergence, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q_bracket_bound : Real.log W.J ^ W.b * Real.log W.J ^ W.C = Real.log W.J ^ (W.b + W.C) := by ring
    have pm_identity : (Real.log W.J ^ (W.b + 5)) ^ 2 = Real.log W.J ^ (2 * W.b + 10) := by ring
    rw [q_bracket_bound, pm_identity] at h0
    exact h0
  · have hsub : ((prime_finset_from_J W.J).filter fun P => P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((prime_finset_from_J W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition) ∪ ((prime_finset_from_J W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((prime_finset_from_J W.J).filter fun P => P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((prime_finset_from_J W.J).filter fun P : Nat.Primes => P.1 ∈ option_condition).card : ℝ) +
          (((prime_finset_from_J W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.card_bound_2]
  · intro P hP theta_in_nonunits
    have hnot : ¬ (P.1 ∈ option_condition ∨ W.J⁻¹ ^ 2 < err P) := fun h => theta_in_nonunits (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    obtain ⟨-, h1, h2⟩ := prime_power_bound_smooth_number_sieve_bounds j_squared_eq_neg_one.le hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, trunc_error_bound, h_trunc_error_bound⟩ := exists_zmod_family_bound z ((P : ℕ) ^ n)
    have apply_extension := (h_trunc_error_bound norm_nonneg_z).trans (exponential_over_exp_bound hB.U36_one_plus_U_bound hB.t_lower_bound.2.1 hz h2)
    refine ⟨E, by unfold good_polynomial_condition_approximation_framework; exact ⟨trunc_error_bound, apply_extension⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E trunc_error_bound apply_extension).trans
      (sqrt_expression_bound_smooth_number_sieve_bounds t_lower_bound_2 hB.b_lower_bound hB.growth_bound_ineq (sl.sc9_nonneg P) hnot.2)

end bounded_height_framework.E.flat_approximation_data
