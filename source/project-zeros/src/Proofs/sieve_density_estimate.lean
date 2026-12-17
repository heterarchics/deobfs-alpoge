module
public import Proofs.bootstrap_iteration
public import Proofs.sieve_counting_bound
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

set_option maxHeartbeats 800000 in
theorem main_density_estimate_sieve_bootstrap_existence : ∀ (c₂ : ℝ) (cG cS : ℕ), bootstrap_condition 1 c₂ cG →
    ∀ (ϑ A a₄ power_bound_property : ℝ) (K box_theta_transform : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ box_theta_transform →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h : ℝ), sc.n = n → x ^ box_theta_transform ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → initial_construction_property w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (mu_transform : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → parameter_conditions η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      mu_transform ≤ power_bound_property * n ^ 3 →
      filter_condition_structure cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      main_construction_type w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) mu_transform n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (true_side_finset : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ true_side_finset ∧ (2 : ℝ) ^ true_side_finset ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max mu_transform 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (main_construction_type w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (step_function_two_values e₀ true_side_finset) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ power_bound_property K box_theta_transform h_threshold_pos power_bound_9 hAK h_a4_zero mat_vec_eq_delta B
  obtain ⟨x₁, hx₁⟩ := log_cubic_bound
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop h_threshold_pos).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|power_bound_property| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT log_height_nonneg hTY h_y_b hSup q _ norm_inv_two_rat_le_one hq3 r N M' g e₀ G' mu_transform hr hN hM' intro_hypothesis_6 hg
    hNM infimum_related_value hG' he₀ h_special_derivation h_infimum_bound_2 S
  obtain ⟨⟨h_x1_prop, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |power_bound_property| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have lx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have rank_subset_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have coeff_sum_bound : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ box_theta_transform := by exact_mod_cast mat_vec_eq_delta
  have h_ceil_bound_7 : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have h_cg_nonneg : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have aux_claim : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_box_theta_lower : (20000 : ℝ) ≤ box_theta_transform := by
    linarith only [coeff_sum_bound, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), h_cg_nonneg, aux_claim, hK0]
  have h_theta_nonzero : box_theta_transform ≠ 0 := by omega
  have eval_nonzero : x ≤ sc.T := (le_self_pow₀ hx1 h_theta_nonzero).trans hT
  have valuation_subring_integral : 0 < sc.T := by linarith only [eval_nonzero, hx0]
  have analytic_approx : 1 ≤ sc.T := by linarith only [eval_nonzero, hx1]
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_five_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_norm_bound_22 : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [eval_nonzero, hxb])
  have linear_le_tower : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_log_two_2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have log_two_pos : 0 < Real.log 2 := by linarith only [linear_le_tower]
  have h_equivariant_perm : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) lx_nonneg
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left rank_subset_le (abs_nonneg B)
    linarith only [h1, h2, h_y_b, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have h_sum_le_n : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have h_cd_positive : ∀ p y : ℝ, 0 ≤ y → p ≤ (box_theta_transform : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((box_theta_transform : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (box_theta_transform : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ box_theta_transform) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have nilpotent_approx_bound : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (box_theta_transform : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact h_cd_positive _ _ hy hk
  have x_le_t_pow_y : ∀ y : ℝ, 0 ≤ y → 1 ≤ (box_theta_transform : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using nilpotent_approx_bound 1 y hy (by simpa using hk)
  have h_le_self_pow : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have h_pow_le_pow_24 : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 power_bound_9
  have maps_into_k_zero : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans h_le_self_pow
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have h_ineq_6 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have h_sq_le_cube : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have zero_character_bounded_denominator : (0 : ℝ) < q := by linarith only [integral_valued_implies_bounded_denominator]
  have t_plus_s1_ne : (0 : ℝ) < sc.T ^ 10 := pow_pos valuation_subring_integral 10
  have h_q_plus_one_bound : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator (one_le_pow₀ analytic_approx)
  obtain ⟨true_side_finset, h_log_ineq_4, h_log_le_5⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [h_q_plus_one_bound])
    (show (1 : ℝ) < 2 by norm_num)
  have h_log_bound_10 : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ true_side_finset := by rw [pow_succ (2 : ℝ) true_side_finset] at h_log_le_5; linarith only [h_log_le_5]
  have h_log_bound_47 : (2 : ℝ) ^ true_side_finset ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact h_log_ineq_4
  have h_log_pow : Real.log ((2 : ℝ) ^ true_side_finset) = true_side_finset * Real.log 2 := Real.log_pow _ _
  have h_last_15 : (true_side_finset : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos true_side_finset) h_log_bound_47
    rw [h_log_pow, Real.log_mul (mul_pos two_pos zero_character_bounded_denominator).ne' t_plus_s1_ne.ne', Real.log_mul two_ne_zero zero_character_bounded_denominator.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_log_bound_92 : Real.log q + 10 * Real.log sc.T ≤ (true_side_finset : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [h_q_plus_one_bound]) h_log_bound_10
    rw [h_log_pow, Real.log_mul zero_character_bounded_denominator.ne' t_plus_s1_ne.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have log_two_bound_2 : (true_side_finset : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [h_last_15, hq3, h_equivariant_perm, hxx, h_sq_le_cube, h_log_two_2, hx1]
  have true_side_bound : (true_side_finset : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left linear_le_tower.le (Nat.cast_nonneg true_side_finset : (0 : ℝ) ≤ true_side_finset)
    linarith only [this, log_two_bound_2, h_ineq_6]
  have sq_le_finset : x ^ 2 ≤ true_side_finset := by
    have := mul_le_mul_of_nonneg_left (h_log_two_2.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg true_side_finset : (0 : ℝ) ≤ true_side_finset)
    linarith only [this, h_log_bound_92, norm_inv_two_rat_le_one, h_lt_ne_zero]
  have h_side_bound : e₀ + (G' + 1) * r ≤ true_side_finset := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ true_side_finset := infimum_related_value.trans ((hx₁ x h_x1_prop n hn2).trans sq_le_finset)
    exact_mod_cast this
  have h_le_finset : e₀ ≤ true_side_finset := le_trans (Nat.le_add_right _ _) h_side_bound
  have hlast : ∀ s, step_function_two_values e₀ true_side_finset s ≤ true_side_finset := by
    intro s
    unfold step_function_two_values
    split_ifs <;> omega
  have two_x_cubed_le_z : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) h_ineq_6
    exact h1.trans (nilpotent_approx_bound 10 _ (by norm_num) (by push_cast; linarith only [h_box_theta_lower]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos valuation_subring_integral _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg valuation_subring_integral.le]
    have eval_sum_result : x ≤ sc.T ^ (1 / 10 : ℝ) := x_le_t_pow_y _ (by norm_num) (by linarith only [h_box_theta_lower])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [eval_sum_result, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have h_ratio_rewrite_2 : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]
    congr 1
    norm_num
  have h_bound_119 : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have h_embedding_prop_2 := mul_le_mul_of_nonneg_left hb ha0.le
  have cast_nat_mul := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have h_eq_image : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [h_ratio_rewrite_2]
    linarith only [h_embedding_prop_2, ha0]
  have surj_witness_3 : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [h_ratio_rewrite_2, h_bound_119]
    linarith only [h_embedding_prop_2, cast_nat_mul, ha0]
  have cons_le_sum_pairs : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := x_le_t_pow_y _ (by norm_num) (by linarith only [h_box_theta_lower])
  have h_mul_self_sqrt : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow valuation_subring_integral]
    ring
  have h_sieve_weight_bound : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos cons_le_sum_pairs).trans (by linarith only [])
  have theta_cubed_bound : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact nilpotent_approx_bound _ _ (by norm_num) (by push_cast; linarith only [coeff_sum_bound, h_ceil_bound_7, h_a4_zero, h_cg_nonneg, aux_claim, hK0])
  have power_inequality_step : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) cons_le_sum_pairs.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have h_pow_inv_mul : x ≤ sc.T ^ (999 / 1000 : ℝ) := x_le_t_pow_y _ (by norm_num) (by linarith only [h_box_theta_lower])
  have h_lift_decomposition : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_pow_inv_mul, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, h_lift_decomposition]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [h_mul_self_sqrt, hlv, h_sieve_weight_bound, theta_cubed_bound, power_inequality_step, cons_le_sum_pairs]
  have h_cast_le_4 : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have h_x_le_shift : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have h_pow_split_4 : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have three_component_ne_zero : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul h_cast_le_4 (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) three_component_ne_zero
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [maps_into_k_zero] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left h_x_le_shift (mul_nonneg three_component_ne_zero maps_into_k_zero.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := h_cd_positive _ _ (by norm_num) (by linarith only [coeff_sum_bound, h_ceil_bound_7, h_cg_nonneg, aux_claim, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := h_pow_split_4.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans (pow_pos valuation_subring_integral cG).le h_infimum_bound_2.t_upper_bound
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : mu_transform ≤ |power_bound_property| * x ^ 3 :=
    h_special_derivation.trans ((mul_le_mul_of_nonneg_right (le_abs_self power_bound_property) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max mu_transform 0 ≤ |power_bound_property| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) h_ineq_6)
  have h_six_le_e : max mu_transform 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) h_ineq_6
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one maps_into_k_zero).mpr (one_le_pow₀ hx1)
  have hD : total_weight_bound_gap_condition_sieve_construction h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) mu_transform ≤
      total_weight_bound_gap_condition_sieve_construction h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max mu_transform 0) := by
    unfold total_weight_bound_gap_condition_sieve_construction
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := spectral_character_approximation.canonical_submodule_pair.approximation_data_admissible_function_sieve.mono
    (D' := total_weight_bound_gap_condition_sieve_construction h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max mu_transform 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have has_deriv_g : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ log_two_pos] at hG'
    exact hG'
  have main_result_9 : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos maps_into_k_zero, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 lx_nonneg)
    linarith only [this, has_deriv_g]
  have fiber_stalk_iso : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have four_element_fin_vector : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ step_function_two_values e₀ true_side_finset s := by
    intro s hs
    unfold step_function_two_values
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) h_side_bound
  have secondary_classification_result : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [fiber_stalk_iso, mul_nonneg aux_claim h_lt_ne_zero]
  have combined_symplectic_specialization_result : ∀ s ≤ r, (r : ℝ) ^ 2 * (step_function_two_values e₀ true_side_finset s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((step_function_two_values e₀ true_side_finset s : ℕ) : ℝ) ≤ true_side_finset := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (step_function_two_values e₀ true_side_finset s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans true_side_bound) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, h_pow_le_pow_24]
  have h_lattice_component : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have h_level7 : ∀ s ≤ r, Real.log ((2 : ℝ) ^ step_function_two_values e₀ true_side_finset s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((step_function_two_values e₀ true_side_finset s : ℕ) : ℝ) * Real.log 2 ≤ true_side_finset * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) log_two_pos.le
    linarith only [h1, log_two_bound_2, two_x_cubed_le_z]
  have level_18_membership : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 log_two_pos.le
    linarith only [fiber_stalk_iso, h2, log_five_nonneg]
  have cg_le_n : (cG : ℝ) ≤ n := by linarith only [h_sum_le_n, aux_claim]
  have h_cs_le_n : (cS : ℝ) ≤ n := by linarith only [h_sum_le_n, h_cg_nonneg]
  have h_sep : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) log_height_nonneg.le
  have level9_prop_instance : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_cg_nonneg
    have h2 := mul_le_mul_of_nonneg_right cg_le_n log_height_nonneg.le
    linarith only [h1, h2]
  have h_level10_structure : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := h_infimum_bound_2.h_log_bound_137
    rw [hsn] at this
    linarith only [this]
  have h_cast_pow_eq : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (h_norm_bound_22.trans hTY) log_five_nonneg (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul h_cs_le_n hTY h_lt_ne_zero (Nat.cast_nonneg _)
    linarith only [h1, h2, h_sep]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY aux_claim
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [h_sum_le_n, h_cg_nonneg]) log_height_nonneg.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (step_function_two_values e₀ true_side_finset) G' (max mu_transform 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => intro_hypothesis_6 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) four_element_fin_vector
    (by simp [step_function_two_values]) main_result_9
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    secondary_classification_result combined_symplectic_specialization_result (hnx.trans h_le_self_pow) (le_max_right _ _) (by linarith only [h_six_le_e, h_pow_le_pow_24]) h_lattice_component (Real.rpow_pos_of_pos valuation_subring_integral _).le h_eq_image h_level7 level_18_membership
    level9_prop_instance h_level10_structure (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) log_five_nonneg) (mul_nonneg aux_claim h_lt_ne_zero)) h_cast_pow_eq
    (hSup r hrs _ _ hs1 hUT) h_infimum_bound_2
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨true_side_finset, max mu_transform 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    h_log_bound_10, h_log_bound_47, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one maps_into_k_zero.le), by linarith only [hinv], by linarith only [hinv, h_six_le_e],
    pow_nonneg maps_into_k_zero.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos valuation_subring_integral _).le)
      (inv_nonneg.mpr valuation_subring_integral.le), surj_witness_3, Real.rpow_nonneg maps_into_k_zero.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [h_a4_zero])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end spectral_character_approximation.sieve_bootstrap_existence
