module

public import Proofs.bounded_growth_ackermann

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds

open Finset

private lemma nat_less_than_two_pow_main_implication_chain_2 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma ackermann26_lower_bound (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have z_sub_x_ne_zero : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, z_sub_x_ne_zero]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma ackermann26_le_27_shift {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma ackermann27_closed_under_bound {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((ackermann26_lower_bound _).trans (ackermann26_le_27_shift le_rfl))

private lemma pow_le_double_exp {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (nat_less_than_two_pow_main_implication_chain_2 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma ackermann27_closed_under_addition {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  ackermann27_closed_under_bound ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (nat_less_than_two_pow_main_implication_chain_2 _).le

private lemma ackermann27_closed_under_multiplication {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  ackermann27_closed_under_bound ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (nat_less_than_two_pow_main_implication_chain_2 _).le

private lemma ackermann27_closed_under_exponentiation {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  ackermann27_closed_under_bound ha hb h₁ h₂ fun _ ha hb => pow_le_double_exp ha hb

private lemma ackermann27_closed_under_factorial {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  ackermann27_closed_under_bound ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (pow_le_double_exp ha ha)

private lemma ackermann_low_level_bounded_by_27 {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (ackermann26_le_27_shift (hu.trans (ack_mono_right 27 (by omega)))))

private lemma linear_le_ackermann27_zero {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma ackermann27_le_ackermann40 {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma diophantine_error_term_real_bound (D d : ℕ) :
    |discriminant_error_term D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold discriminant_error_term
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma ceiling_counting_error_upper_bound {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈counting_error_term N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have lift_seq_eq_upper : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by linarith
  have corollary_Q : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ h_poly_coeff_nonneg]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one h_poly_coeff_nonneg]; exact lift_seq_eq_upper
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt corollary_Q.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have h_log_le_pj : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have height_log_bound_3 : Real.log A ≤ K :=
    (Real.log_le_self h_poly_coeff_nonneg.le).trans (by exact_mod_cast hA)
  have log_bound_2 : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold counting_error_term
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem main_theorem_bounded_growth : bounded_growth_prop := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr h_ackermann_bound_3 ackermann_bound l1_le_ackermann h_l2_bound h_block_diag_support bN delta_ratio_valuation_bound tower_function_growth_tower_construction g n d
  unfold shifted_ackermann at h_ackermann_bound_3 ackermann_bound l1_le_ackermann h_l2_bound h_block_diag_support bN delta_ratio_valuation_bound tower_function_growth_tower_construction
  dsimp only [explicit_height_constant_height_discriminant_degree_bounds]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := explicit_degree_bound_height_discriminant_degree_bounds M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈counting_error_term N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have h_d_le_dd : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((ackermann_bound g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (ceiling_counting_error_upper_bound ((bN g M).trans (ack_le_ack hr le_rfl))
            ((delta_ratio_valuation_bound g M).trans (ack_le_ack hr le_rfl)) (tower_function_growth_tower_construction g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ h_d_le_dd)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have finrank_eq_3 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |discriminant_error_term D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈counting_error_term N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |discriminant_error_term D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (diophantine_error_term_real_bound D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈counting_error_term N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (finrank_eq_3.trans (Nat.cast_le.mpr (ackermann27_le_ackermann40 (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have hn : n ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have hd : d ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have z_sub_x_ne_zero : 8 ≤ ack 27 (x + 0) := linear_le_ackermann27_zero (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    ackermann_low_level_bounded_by_27 hr (h_ackermann_bound_3 g n) (linear_le_ackermann27_zero (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    ackermann_low_level_bounded_by_27 hr (l1_le_ackermann g) (linear_le_ackermann27_zero (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    ackermann_low_level_bounded_by_27 hr (h_l2_bound g) (linear_le_ackermann27_zero (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    ackermann_low_level_bounded_by_27 hr (h_block_diag_support g) (linear_le_ackermann27_zero (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    ackermann27_closed_under_multiplication (ackermann27_closed_under_multiplication hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have h_closed_ball_prop : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    ackermann27_closed_under_multiplication hP hP (by norm_num) (by norm_num)
  have h_continuous_bound : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    ackermann27_closed_under_multiplication hM₁ h_closed_ball_prop (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := ackermann27_closed_under_multiplication z_sub_x_ne_zero h_continuous_bound (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := ackermann27_closed_under_exponentiation hMb h2 (by norm_num) (by norm_num)
  have h_nonneg_ratio : 4 * M ^ 2 ≤ ack 27 (x + 8) := ackermann27_closed_under_multiplication h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := ackermann27_closed_under_multiplication h2 hg (by norm_num) (by norm_num)
  have h_submodule_pow_le : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    ackermann27_closed_under_exponentiation h_nonneg_ratio h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    ackermann27_closed_under_factorial h_submodule_pow_le (by norm_num)
  have level_dvd_m : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := ackermann27_closed_under_multiplication hd h_nonneg_ratio (by norm_num) (by norm_num)
  have H_product_rule : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    ackermann27_closed_under_multiplication hfac level_dvd_m (by norm_num) (by norm_num)
  have h_param_power_bound : D ≤ ack 27 (x + 12) := by
    rw [hD, explicit_degree_bound_height_discriminant_degree_bounds]
    exact ackermann27_closed_under_addition H_product_rule h_nonneg_ratio (by norm_num) (by norm_num)
  have h_norm_bound_6 : D * d ≤ ack 27 (x + 13) := ackermann27_closed_under_multiplication h_param_power_bound hd (by norm_num) (by norm_num)
  have h_vec_mul_zero_2 : g + M ≤ ack 27 (x + 7) := ackermann27_closed_under_addition hg hMb (by norm_num) (by norm_num)
  have h_ackermann_bound : g + M + 5 ≤ ack 27 (x + 8) := ackermann27_closed_under_addition h_vec_mul_zero_2 h5 (by norm_num) (by norm_num)
  have log_approx_bound : K ≤ ack 27 (x + 9) := ackermann_low_level_bounded_by_27 le_rfl le_rfl h_ackermann_bound (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := ackermann27_closed_under_factorial log_approx_bound (by norm_num)
  have pow_four_pos : 4 * g ≤ ack 27 (x + 1) := ackermann27_closed_under_multiplication h4 hg (by norm_num) (by norm_num)
  have h_eta : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    ackermann27_closed_under_exponentiation hKf pow_four_pos (by norm_num) (by norm_num)
  have k_subset_k' : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    ackermann27_closed_under_multiplication log_approx_bound h_eta (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    ackermann27_closed_under_addition k_subset_k' log_approx_bound (by norm_num) (by norm_num)
  have ack_bound : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    ackermann27_closed_under_multiplication h_norm_bound_6 hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := ackermann27_closed_under_addition hg hn (by norm_num) (by norm_num)
  have ackermann_bound_3 : g + n + M ≤ ack 27 (x + 7) := ackermann27_closed_under_addition hgn hMb (by norm_num) (by norm_num)
  have h_ack_bound : g + n + M + D * d ≤ ack 27 (x + 14) :=
    ackermann27_closed_under_addition ackermann_bound_3 h_norm_bound_6 (by norm_num) (by norm_num)
  have h_sum_le_ack : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    ackermann27_closed_under_addition h_ack_bound h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := ackermann_low_level_bounded_by_27 le_rfl le_rfl h_sum_le_ack (by norm_num)
  have log_height_bound_2 : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    ackermann27_closed_under_addition hQb ack_bound (by norm_num) (by norm_num)
  have h_one_le_pow_3 : D * d + 1 ≤ ack 27 (x + 14) := ackermann27_closed_under_addition h_norm_bound_6 h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    ackermann27_closed_under_multiplication h_one_le_pow_3 log_height_bound_2 (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := ackermann27_closed_under_factorial h_param_power_bound (by norm_num)
  have ackermann_bound_2 : D + D.factorial ≤ ack 27 (x + 14) := ackermann27_closed_under_addition h_param_power_bound hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    ackermann27_closed_under_multiplication h_norm_bound_6 ackermann_bound_2 (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := ackermann27_closed_under_addition hg h1 (by norm_num) (by norm_num)
  have h_ineq : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    ackermann27_closed_under_multiplication hg1 hdisc (by norm_num) (by norm_num)
  exact ackermann27_closed_under_addition h_ineq hS (by norm_num) (by norm_num)

end bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds
