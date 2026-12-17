module

public import Proofs.ceil_logb_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem multi_inequality_chain_2 {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) (d : ℕ) (hd : 1 ≤ d) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
      0 ≤ linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) ∧
      (2 : ℝ) ^ choose_gal_lift A x * (linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * choose_gal_lift A x / x ^ c₀) ≤ 1 ∧
      three_times_exponential_bound (choose_gal_lift A x) (64 * n) (prime_scaled_bound N n M) (linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀)) (x ^ c₀)
          (Real.sqrt (N * n * M * (eval_S n + 1) * d * 4 * n)) /
        Real.sqrt ((N * n * M * ((eval_S n + 1) * 2 ^ choose_gal_lift A x) : ℕ) : ℝ) ≤ x ^ (-A) := by
  have h_poly_coeff_nonneg : 0 ≤ 2 * A + 7 := by linarith
  have hc0 : 2 * A + 20 ≤ c₀ := by linarith [abs_nonneg aQ]
  refine ⟨max (max 1 (2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25)))) (7 + 4 * (d : ℝ)), ?_⟩
  intro x hx n hn hnx N M hN hM hNM
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxK : 2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25)) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxd : 7 + 4 * (d : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n_le_x_2 : (n : ℝ) ≤ x := by
    calc (n : ℝ) ≤ x ^ (0.9 : ℝ) := hnx
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have m1 : x ^ (2 * A + 7) * x ^ (2 : ℝ) * x ^ (-(3 * A + 12)) ≤ x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have double_poly_map : x ^ (2 * A + 7) * x ^ (2 : ℝ) * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have implication_chain_3 : x ^ (2 * A + 7) * x * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
    have h : x ^ (2 * A + 7) * x ^ (1 : ℝ) * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rwa [Real.rpow_one] at h
  have galois_division_valuation : x ^ (2 * A + 7) * x ^ (-c₀) ≤ x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hinv : x ^ (-1 : ℝ) * (2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25))) ≤ 1 := by
    rw [Real.rpow_neg_one, inv_mul_le_iff₀ hx0]; linarith
  have triangular_expr_bound : d_times_triangular_expression d n ≤ 2601 * d * n ^ 2 := by
    unfold d_times_triangular_expression eval_S
    have h1 : 50 * n * (50 * n + 1) / 2 ≤ 50 * n * (50 * n + 1) := Nat.div_le_self _ _
    have h2 : n ≤ n ^ 2 := by nlinarith
    calc d * (50 * n * (50 * n + 1) / 2 + (50 * n + 1) * n)
        ≤ d * (50 * n * (50 * n + 1) + (50 * n + 1) * n) := by gcongr
      _ ≤ 2601 * d * n ^ 2 := by nlinarith [Nat.mul_le_mul_left (51 * d) h2]
  have h_remaining_assumption : (d_times_triangular_expression d n : ℝ) ≤ 2601 * d * x ^ (2 : ℝ) := by
    have h1 : (d_times_triangular_expression d n : ℝ) ≤ 2601 * d * (n : ℝ) ^ 2 := by exact_mod_cast triangular_expr_bound
    have h2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) n_le_x_2 2
    rw [Real.rpow_two]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2601 * d)]
  have nonvanishing_log_representation : Real.logb 2 x ≤ 2 * x := by
    rw [← Real.log_div_log, div_le_iff₀ (Real.log_pos one_lt_two)]
    linarith [Real.log_le_sub_one_of_pos hx0, Real.log_two_gt_d9,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hx0.le]
  have hg : (choose_gal_lift A x : ℝ) ≤ (4 * A + 25) * x := by
    have := log_upper_bound hA hx1
    linarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation h_poly_coeff_nonneg]
  have hS : 1 / x ^ c₀ = x ^ (-c₀) := by rw [Real.rpow_neg hx0.le, one_div]
  have he0 : 0 < x ^ (-(3 * A + 12)) := Real.rpow_pos_of_pos hx0 _
  have hs0 : 0 < x ^ (-c₀) := Real.rpow_pos_of_pos hx0 _
  have h_log_height_nonneg_4 : 0 < x ^ (2 * A + 7) := Real.rpow_pos_of_pos hx0 _
  have h_subset_span := upper_bound_power hA hx1
  have eval_homogenized := lower_bound_power hA hx1
  have hP0 : (0 : ℝ) < 2 ^ choose_gal_lift A x := by positivity
  have h_nonneg_product_41 : (0 : ℝ) ≤ d_times_triangular_expression d n := Nat.cast_nonneg _
  have l_pos : 0 ≤ linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) := by
    unfold linear_fraction_bound
    rw [hS]
    have := mul_nonneg h_nonneg_product_41 (add_pos he0 hs0).le
    linarith
  have h2 : (2 : ℝ) ^ choose_gal_lift A x * (linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * choose_gal_lift A x / x ^ c₀) ≤ 1 := by
    have opaque_X_property_from_group_data : linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * choose_gal_lift A x / x ^ c₀ ≤
        2601 * d * x ^ (2 : ℝ) * (x ^ (-(3 * A + 12)) + x ^ (-c₀)) + 4 * x ^ (-c₀) +
          3 * ((4 * A + 25) * x) * x ^ (-c₀) := by
      unfold linear_fraction_bound
      rw [div_eq_mul_one_div (3 * (choose_gal_lift A x : ℝ)), hS]
      linarith [mul_le_mul_of_nonneg_right h_remaining_assumption (add_pos he0 hs0).le,
        mul_le_mul_of_nonneg_right hg (mul_pos three_pos hs0).le]
    have hnn : 0 ≤ linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * choose_gal_lift A x / x ^ c₀ :=
      add_nonneg l_pos (div_nonneg (by positivity) (Real.rpow_pos_of_pos hx0 _).le)
    calc (2 : ℝ) ^ choose_gal_lift A x * (linear_fraction_bound d n (x ^ (-(3 * A + 12))) (x ^ c₀) + 3 * choose_gal_lift A x / x ^ c₀)
        ≤ 2 ^ 11 * x ^ (2 * A + 7) * (2601 * d * x ^ (2 : ℝ) * (x ^ (-(3 * A + 12)) + x ^ (-c₀)) +
            4 * x ^ (-c₀) + 3 * ((4 * A + 25) * x) * x ^ (-c₀)) :=
          mul_le_mul h_subset_span opaque_X_property_from_group_data hnn (mul_pos (by norm_num) h_log_height_nonneg_4).le
      _ ≤ x ^ (-1 : ℝ) * (2 ^ 11 * (2 * 2601 * (d : ℝ) + 4 + 3 * (4 * A + 25))) := by
          linarith [mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 2 ^ 11 * 2601 * d),
            mul_le_mul_of_nonneg_left double_poly_map (by positivity : (0 : ℝ) ≤ 2 ^ 11 * 2601 * d),
            mul_le_mul_of_nonneg_left galois_division_valuation (by norm_num : (0 : ℝ) ≤ 2 ^ 13),
            mul_le_mul_of_nonneg_left implication_chain_3 (by linarith : (0 : ℝ) ≤ 2 ^ 11 * 3 * (4 * A + 25))]
      _ ≤ 1 := hinv
  refine ⟨l_pos, h2, ?_⟩
  have hS1 : 1 / x ^ c₀ ≤ 1 := by
    rw [hS]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hpP : x ^ (A + 2) ≤ Real.sqrt ((2 : ℝ) ^ choose_gal_lift A x) := by
    apply (Real.le_sqrt (Real.rpow_nonneg hx0.le _) hP0.le).mpr
    have e : (x ^ (A + 2)) ^ 2 = x ^ (2 * A + 4) := by
      rw [pow_two, ← Real.rpow_add hx0]; congr 1; ring
    rw [e]
    calc x ^ (2 * A + 4) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ 2 ^ choose_gal_lift A x := by linarith
  have hxp : x ^ 2 ≤ x ^ (-A) * Real.sqrt ((2 : ℝ) ^ choose_gal_lift A x) := by
    calc x ^ 2 = x ^ (-A) * x ^ (A + 2) := by
          rw [← Real.rpow_add hx0, show -A + (A + 2) = (2 : ℝ) by ring, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpP (Real.rpow_pos_of_pos hx0 _).le
  have h7 : 7 + 4 * (d : ℝ) * n ≤ x ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left n_le_x_2 (by positivity : (0 : ℝ) ≤ 4 * d),
      mul_le_mul_of_nonneg_right hxd hx0.le]
  have key : ∀ (Θ a eL S ρ D sQ r t p : ℝ), 1 ≤ Θ → (2 : ℝ) ^ choose_gal_lift A x * (eL + 3 * choose_gal_lift A x / S) ≤ 1 →
      1 / S ≤ 1 → a = sQ⁻¹ → 1 ≤ sQ → 1 ≤ r → t ≤ 4 * d * n → ρ = sQ * (r * t) →
      D = sQ * (r * p) → 0 < p → x ^ 2 ≤ x ^ (-A) * p →
      (3 * ((2 : ℝ) ^ choose_gal_lift A x / Θ * (eL + 3 * choose_gal_lift A x / S) + 1 / S) / a + ρ + 1) / D ≤ x ^ (-A) := by
    intro Θ a eL S ρ D sQ r t p hΘ hP hS1 ha h_s_q_le_eta hr ht hρ hD hp hxp
    have h1 : (2 : ℝ) ^ choose_gal_lift A x / Θ * (eL + 3 * choose_gal_lift A x / S) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
    have hst : (2 : ℝ) ^ choose_gal_lift A x / Θ * (eL + 3 * choose_gal_lift A x / S) + 1 / S ≤ 2 := by linarith
    have h_sq_nonneg : 0 ≤ sQ := by linarith
    have hsr : 1 ≤ sQ * r := one_le_mul_of_one_le_of_one_le h_s_q_le_eta hr
    have h_sum_pos : 0 ≤ sQ * r := by linarith
    rw [hD, ha, div_le_iff₀ (mul_pos (by linarith) (mul_pos (by linarith) hp)), div_inv_eq_mul, hρ]
    generalize (2 : ℝ) ^ choose_gal_lift A x / Θ * (eL + 3 * choose_gal_lift A x / S) + 1 / S = u at hst ⊢
    linarith [mul_le_mul_of_nonneg_right hst h_sq_nonneg, mul_le_mul_of_nonneg_left ht h_sum_pos,
      mul_le_mul_of_nonneg_left h7 h_sum_pos, mul_le_mul_of_nonneg_left hr h_sq_nonneg,
      mul_le_mul_of_nonneg_left hxp h_sum_pos]
  have ha : (prime_scaled_bound N n M : ℝ) = (Real.sqrt ((N : ℝ) * n * M))⁻¹ := by
    unfold prime_scaled_bound
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    simp only [Nat.cast_mul]
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  have h_q_plus_one_bound : (1 : ℝ) ≤ (N : ℝ) * n * M := by
    have h : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hn) hM
    simpa only [Nat.cast_mul] using h
  have h_sqrt_ge_one : 1 ≤ Real.sqrt ((N : ℝ) * n * M) :=
    le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt h_q_plus_one_bound)
  have hr1 : 1 ≤ Real.sqrt (50 * (n : ℝ) + 1) :=
    le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt (by linarith))
  have hy : (1 : ℝ) ≤ 4 * d * n := by
    have := mul_le_mul moller_column_decomposition hn1 zero_le_one (by linarith)
    linarith
  have ht : Real.sqrt (4 * d * n) ≤ 4 * d * n := by
    calc Real.sqrt (4 * d * n) ≤ Real.sqrt ((4 * d * n) ^ 2) := Real.sqrt_le_sqrt (by
        linarith [mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ 4 * d * n)])
      _ = 4 * d * n := Real.sqrt_sq (by positivity)
  have hρ : Real.sqrt (N * n * M * (eval_S n + 1) * d * 4 * n) =
      Real.sqrt ((N : ℝ) * n * M) * (Real.sqrt (50 * (n : ℝ) + 1) * Real.sqrt (4 * d * n)) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 50 * (n : ℝ) + 1 by positivity) (4 * d * n),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ (N : ℝ) * n * M by positivity)]
    congr 1; simp only [eval_S]; push_cast; ring
  have hden : Real.sqrt ((N * n * M * ((eval_S n + 1) * 2 ^ choose_gal_lift A x) : ℕ) : ℝ) =
      Real.sqrt ((N : ℝ) * n * M) * (Real.sqrt (50 * (n : ℝ) + 1) * Real.sqrt ((2 : ℝ) ^ choose_gal_lift A x)) := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 50 * (n : ℝ) + 1 by positivity) ((2 : ℝ) ^ choose_gal_lift A x),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ (N : ℝ) * n * M by positivity)]
    congr 1; simp only [eval_S]; push_cast; ring
  rw [hρ, hden]
  unfold three_times_exponential_bound
  exact key _ _ _ _ _ _ _ _ _ _ (by linarith) h2 hS1 ha h_sqrt_ge_one hr1 ht rfl rfl
    (Real.sqrt_pos.mpr hP0) hxp

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve
