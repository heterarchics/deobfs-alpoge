module
public import Proofs.coprime_power_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Polynomial

def bounding_function_valuation_height_bounds_5 (k c : ℕ) : ℕ := (k ^ k * c) ^ 4

theorem bounding_function_monotone_valuation_height_bounds_5_2 (k : ℕ) : Monotone (bounding_function_valuation_height_bounds_5 k) := fun _ _ h =>
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4

private lemma nat_pow_primrec2_primrec_composite_bound : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem bounding_function_primrec : Primrec₂ bounding_function_valuation_height_bounds_5 :=
  nat_pow_primrec2_primrec_composite_bound.comp (Primrec.nat_mul.comp (nat_pow_primrec2_primrec_composite_bound.comp Primrec.fst Primrec.fst) Primrec.snd)
    (Primrec.const 4)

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

theorem bound_on_n_and_d {K : ℕ → ℕ → ℕ → ℕ} (hK : resultant_height_bound_variant K) {n d k y l : ℕ}
    (h : ap_product_is_perfect_power n d k y l) (exists_compatible_beta : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ bounding_function_valuation_height_bounds_5 k (K k (k ^ k) 3) ∧ d ≤ bounding_function_valuation_height_bounds_5 k (K k (k ^ k) 3) := by
  set c : ℕ := K k (k ^ k) 3 with h_c_def_3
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
  have ideal_restriction_norm_bound := max_ab_power_bound_via_K_product hK k 3 (s := Finset.range k) subset_rfl hn hnd
  rw [Finset.card_range] at ideal_restriction_norm_bound
  have H_product_rule : (∏ t ∈ Finset.range k, (n + t * d)) = y ^ l := hy
  rw [H_product_rule, radical_power_invariance_valuation_height_bounds_5_3 y h_last_bound, ← Nat.cast_max, ← hm, ← h_c_def_3] at ideal_restriction_norm_bound
  have im_lower_bound_relaxation : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  rw [im_lower_bound_relaxation] at ideal_restriction_norm_bound
  have hypos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · have := arithmetic_progression_product_positivity d k hn
      rw [hy, h0, zero_pow h_last_bound] at this
      exact absurd this (lt_irrefl 0)
    · exact h0
  have hyR : (radical_diophantine_approximation_height_bounds y : ℝ) ≤ y := by exact_mod_cast radical_le_self_valuation_height_bounds_5_3 hypos
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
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
  have hchain : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by
    calc (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) ≤ c * radical_diophantine_approximation_height_bounds y := ideal_restriction_norm_bound
      _ ≤ c * y := mul_le_mul_of_nonneg_left hyR hc0
      _ ≤ c * ((k : ℝ) * m) ^ ((k : ℝ) / l) := mul_le_mul_of_nonneg_left h_place_attained hc0
      _ = c * ((k : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) / l)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ c * ((k : ℝ) ^ (k : ℝ) * (m : ℝ) ^ ((k : ℝ) / l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le from_membership h_div_le_self_3) (by positivity)) hc0
      _ = (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := by rw [Real.rpow_natCast]; ring
  have hsplit : (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) =
      (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) := by
    rw [← Real.rpow_add floor_log_pos]
    congr 1
    ring
  have h_divisibility_cond : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
    Real.rpow_le_rpow_of_exponent_le h_abs_m_eq exp_nilpotent_intertiner
  have hq : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ k * c := by
    have hpos : 0 < (m : ℝ) ^ ((k : ℝ) / l) := by positivity
    have : (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4) ≤
        (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := by
      calc (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((1 : ℝ) / 4)
          ≤ (m : ℝ) ^ ((k : ℝ) / l) * (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4 - k / l) :=
            mul_le_mul_of_nonneg_left h_divisibility_cond hpos.le
        _ = (m : ℝ) ^ ((k : ℝ) - 2 - 1 / 4) := hsplit.symm
        _ ≤ (k : ℝ) ^ k * c * (m : ℝ) ^ ((k : ℝ) / l) := hchain
        _ = (m : ℝ) ^ ((k : ℝ) / l) * ((k : ℝ) ^ k * c) := mul_comm _ _
    exact le_of_mul_le_mul_left this hpos
  have exp_inv_level_two : (m : ℝ) ≤ ((k : ℝ) ^ k * c) ^ 4 := by
    have h2 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = m := by
      rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.rpow_inv_natCast_pow floor_log_pos.le (by norm_num)
    calc (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := h2.symm
      _ ≤ ((k : ℝ) ^ k * c) ^ 4 := pow_le_pow_left₀ (by positivity) hq 4
  have h_abs_m_bound : m ≤ bounding_function_valuation_height_bounds_5 k c := by
    unfold bounding_function_valuation_height_bounds_5
    exact_mod_cast exp_inv_level_two
  exact ⟨((le_max_left n d).trans_eq hm.symm).trans h_abs_m_bound, ((le_max_right n d).trans_eq hm.symm).trans h_abs_m_bound⟩

end valuation_height_bounds_4
