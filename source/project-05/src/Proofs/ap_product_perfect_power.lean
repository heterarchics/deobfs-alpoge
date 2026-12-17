module
public import Proofs.bounded_existence_valuation
public import Proofs.radical_product_lower_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma radical_power_invariance_valuation_height_bounds_5_3 (y : ℕ) {l : ℕ} (hl : l ≠ 0) : radical_diophantine_approximation_height_bounds (y ^ l) = radical_diophantine_approximation_height_bounds y := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow y hl]

private lemma radical_le_self_valuation_height_bounds_5_3 {y : ℕ} (hy : 0 < y) : radical_diophantine_approximation_height_bounds y ≤ y :=
  Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)

private lemma arithmetic_progression_product_upper_bound (n d k : ℕ) : arithmetic_progression_product n d k ≤ (k * max n d) ^ k := by
  unfold arithmetic_progression_product
  calc ∏ i ∈ Finset.range k, (n + i * d) ≤ (k * max n d) ^ (Finset.range k).card := by
        apply Finset.prod_le_pow_card
        intro i hi
        rw [Finset.mem_range] at hi
        calc n + i * d ≤ max n d + i * max n d :=
              add_le_add (le_max_left _ _) (Nat.mul_le_mul_left i (le_max_right _ _))
          _ = (i + 1) * max n d := by ring
          _ ≤ k * max n d := Nat.mul_le_mul_right _ hi
    _ = (k * max n d) ^ k := by rw [Finset.card_range]

private lemma arithmetic_progression_product_positivity {n : ℕ} (d k : ℕ) (hn : 0 < n) : 0 < arithmetic_progression_product n d k :=
  Finset.prod_pos fun _ _ => lt_of_lt_of_le hn (Nat.le_add_right _ _)

private lemma arithmetic_progression_product_lower_bound_valuation_height_bounds_5_3 {n d k : ℕ} (hn : 0 < n) (hd : 0 < d) (hk : 2 ≤ k) :
    2 ≤ arithmetic_progression_product n d k := by
  have hdvd : n + 1 * d ∣ arithmetic_progression_product n d k :=
    Finset.dvd_prod_of_mem (fun i => n + i * d) (Finset.mem_range.mpr (by omega))
  have := Nat.le_of_dvd (arithmetic_progression_product_positivity d k hn) hdvd
  omega

private lemma bounded_solutions_of_ap_product_perfect_power (hF : coprime_value_lower_bound) (k : ℕ) :
    ∃ B : ℕ, ∀ n d y l : ℕ, ap_product_is_perfect_power n d k y l → (5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) → n ≤ B ∧ d ≤ B := by
  obtain ⟨c, hc, hcb⟩ := radical_product_lower_bound hF k k (ε := 1 / 4) (by norm_num)
  refine ⟨⌈((k : ℝ) ^ k / c) ^ 4⌉₊, fun n d y l h exists_compatible_beta => ?_⟩
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, m = max n d := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := le_trans hn ((le_max_left n d).trans_eq hm.symm)
  have h_abs_m_eq : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have floor_log_pos : (0 : ℝ) < m := by linarith
  have l_eq_x : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h_last_bound : l ≠ 0 := by omega
  have from_membership : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have ideal_restriction_norm_bound := hcb (Finset.range k) subset_rfl (Finset.card_range k) n d hn hd hnd
  have H_product_rule : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [H_product_rule, radical_power_invariance_valuation_height_bounds_5_3 y h_last_bound, ← Nat.cast_max, ← hm] at ideal_restriction_norm_bound
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := arithmetic_progression_product_positivity d k hn
      rw [hy, h0, zero_pow h_last_bound] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (radical_diophantine_approximation_height_bounds y : ℝ) ≤ y := by exact_mod_cast radical_le_self_valuation_height_bounds_5_3 hypos
  have h_pow_le_prod : y ^ l ≤ (k * m) ^ k := by rw [← hy, hm]; exact arithmetic_progression_product_upper_bound n d k
  have h_pow_le_mul_2 : (y : ℝ) ^ l ≤ ((k : ℝ) * m) ^ k := by exact_mod_cast h_pow_le_prod
  have h_place_attained : (y : ℝ) ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
    calc (y : ℝ) = ((y : ℝ) ^ l) ^ ((l : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg y) h_last_bound).symm
      _ ≤ (((k : ℝ) * m) ^ k) ^ ((l : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h_pow_le_mul_2 (by positivity)
      _ = ((k : ℝ) * m) ^ ((k : ℝ) / l) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]
  have h_div_le_self_3 : (k : ℝ) / l ≤ k := div_le_self (Nat.cast_nonneg k) (by linarith)
  have exp_nilpotent_intertiner : (1 : ℝ) / 4 ≤ (k : ℝ) - 2 - 1 / 4 - k / l := by
    rcases exists_compatible_beta with h5 | ⟨h4, h3⟩
    · have h_five_le_k : (5 : ℝ) ≤ k := by exact_mod_cast h5
      have : (k : ℝ) / l ≤ k / 2 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) l_eq_x
      linarith
    · have h_iterate_bound_2 : (3 : ℝ) ≤ l := by exact_mod_cast h3
      have h_complexity_bound : (k : ℝ) = 4 := by exact_mod_cast h4
      have : (k : ℝ) / l ≤ k / 3 :=     div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by norm_num) h_iterate_bound_2
      rw [h_complexity_bound] at this ⊢
      linarith
  have hchain : c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ y := le_trans ideal_restriction_norm_bound hyR
      _ ≤ ((k : ℝ) * m) ^ ((k : ℝ) / l) := h_place_attained
      _ = (k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le from_membership h_div_le_self_3) (by positivity)
      _ = (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add floor_log_pos]
    congr 1
    ring
  have h_divisibility_cond : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_abs_m_eq exp_nilpotent_intertiner
  have hq : c * (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4)) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((1 : ℝ) / 4))
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_divisibility_cond hc.le) hpos.le
        _ = c * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := by rw [hsplit]; ring
        _ ≤ (k : ℝ) ^ k * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * (k : ℝ) ^ k := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have exp_inv_level_two : (m : ℝ) ≤ ((k : ℝ) ^ k / c) ^ 4 := by
    have h1 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact hq
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow floor_log_pos.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k / c) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h_abs_m_bound : m ≤ ⌈((k : ℝ) ^ k / c) ^ 4⌉₊ := by
    have := le_trans exp_inv_level_two (Nat.le_ceil _)
    exact_mod_cast this
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_abs_m_bound, ((le_max_right n d).trans_eq hm.symm).trans h_abs_m_bound⟩

theorem solution_set_finiteness (hF : coprime_value_lower_bound) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | ap_product_is_perfect_power t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ∧
      (5 ≤ t.2.2.1 ∨ (t.2.2.1 = 4 ∧ 3 ≤ t.2.2.2.2))}.Finite := by
  obtain ⟨k₀, hk₀⟩ := bounded_existence_valuation_height_bounds_5 hF
  choose B hB using bounded_solutions_of_ap_product_perfect_power hF
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k ∈ Finset.range k₀, B k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (k₀ * D) ^ k₀ := ⟨_, rfl⟩
  refine ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
    ((Set.finite_Iic (X + k₀ + D)).prod ((Set.finite_Iic (X + k₀ + D)).prod
      (Set.finite_Iic (X + k₀ + D)))))).subset ?_
  rintro ⟨n, d, k, y, l⟩ ⟨h, exists_compatible_beta⟩
  dsimp only at h exists_compatible_beta
  have hk : k < k₀ := hk₀ n d k y l h
  obtain ⟨hnB, d_le_b⟩ := hB k n d y l h exists_compatible_beta
  have hBD : B k ≤ D := hD ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hn : n ≤ D := hnB.trans hBD
  have hd : d ≤ D := d_le_b.trans hBD
  obtain ⟨quadratic_form_real_part_nonnegativity, moller_character_formula, -, hl, hy⟩ := h
  have h_last_bound : l ≠ 0 := by omega
  have transfer_prop_a : 2 ≤ k := by rcases exists_compatible_beta with h5 | ⟨h4, -⟩ <;> omega
  have hP : y ^ l ≤ X := by
    rw [← hy, hX]
    calc arithmetic_progression_product n d k ≤ (k * max n d) ^ k := arithmetic_progression_product_upper_bound n d k
      _ ≤ (k₀ * D) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul hk.le (max_le hn hd)) k
      _ ≤ (k₀ * D) ^ k₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk.le
  have two_p_ne_zero : 2 ≤ y ^ l := hy ▸ arithmetic_progression_product_lower_bound_valuation_height_bounds_5_3 quadratic_form_real_part_nonnegativity moller_character_formula transfer_prop_a
  have h_two_y_is_unit : 2 ≤ y := by
    rcases Nat.lt_or_ge y 2 with h | h
    · interval_cases y <;> simp [zero_pow h_last_bound] at two_p_ne_zero
    · exact h
  have h_dist : y ≤ X := (Nat.le_self_pow h_last_bound y).trans hP
  have h_le_bound : l ≤ X := (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left h_two_y_is_unit l).trans hP)
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

end valuation_height_bounds_4
