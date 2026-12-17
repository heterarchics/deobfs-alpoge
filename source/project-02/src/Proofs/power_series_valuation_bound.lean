import Proofs.truncated_weighted_norm_2

noncomputable section

open PowerSeries Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.power_series_valuation_single_bound
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.truncated_weighted_norm_sum

variable {R : Type} [CommRing R]

theorem power_series_valuation_bound {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {a b K : ℕ} {t : R} {Y P : PowerSeries R}
    {ι : Type} {L : Finset ι} {c : ι → R} {e f g : ι → ℕ} {r x δ A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (h_delta_nonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hA : 0 ≤ A) (hP0 : constantCoeff P = 0)
    (hP : C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
      ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = P)
    (hY : ∀ W, house_weighted_sum ν r W (Y - 1) ≤ x) (ht : ν t ≤ A) (hc : ∀ i ∈ L, ν (c i) ≤ A) (he : ∀ i ∈ L, 1 ≤ e i)
    (hf : ∀ i ∈ L, f i ≤ K) (hg : ∀ i ∈ L, g i ≤ K) (ha : a ≤ K) (hb : b ≤ K) (hL : L.card ≤ K)
    (hineq : A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) ≤ δ) :
    ∀ W, house_weighted_sum ν r W P ≤ δ := by
  have h2K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hmono : ∀ n ≤ K, (n : ℝ) * 2 ^ n ≤ K * 2 ^ K := fun n hn =>
    mul_le_mul (by exact_mod_cast hn) (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by positivity)
  have hpow2 : ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → ∀ n ≤ K, (1 + y) ^ n ≤ 2 ^ K := fun hy0 hy1 n hn =>
    (pow_le_pow_left₀ (by linarith) (by linarith) n).trans (pow_le_pow_right₀ (by norm_num) hn)
  intro W
  induction W with
  | zero =>
    simp [house_weighted_sum, hP0]
    exact h_delta_nonneg
  | succ W ih =>
    set T := ∑ j ∈ range a, ((1 + P) ^ j - 1) with ht_def
    set S := ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i with h_s_def_3
    have hP1 : house_weighted_sum ν r W ((1 + P) - 1) ≤ δ := by rwa [add_sub_cancel_left]
    have valuation_subring_integral_2 : constantCoeff T = 0 := by simp [ht_def, hP0]
    have hT : house_weighted_sum ν r W T ≤ K * (K * 2 ^ K * δ) := by
      refine (truncated_norm_finset_sum_le hr0 W _ _).trans ?_
      have log_height_bound : ∀ j ∈ range a, house_weighted_sum ν r W ((1 + P) ^ j - 1) ≤ K * 2 ^ K * δ := by
        intro j hj
        have h_val_lt_one_3 : j ≤ K := (Finset.mem_range.mp hj).le.trans ha
        calc house_weighted_sum ν r W ((1 + P) ^ j - 1) ≤ (1 + δ) ^ j - 1 := norm_pow_one_sub_le hr0 W hP1 j
          _ ≤ j * 2 ^ j * δ := one_plus_x_pow_sub_le h_delta_nonneg hδ1 j
          _ ≤ K * 2 ^ K * δ := mul_le_mul_of_nonneg_right (hmono j h_val_lt_one_3) h_delta_nonneg
      refine (Finset.sum_le_sum log_height_bound).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
    have wronskian_vanishing_membership : house_weighted_sum ν r (W + 1) (P * T) ≤ δ * (K * (K * 2 ^ K * δ)) :=
      (norm_mul_zero_const_succ_le hr0 W hP0 valuation_subring_integral_2).trans
        (mul_le_mul ih hT (house_weighted_sum_nonneg hr0 W T) h_delta_nonneg)
    have h_kappa_prop : house_weighted_sum ν r (W + 1) (Y ^ b - 1) ≤ K * 2 ^ K * x :=
      calc house_weighted_sum ν r (W + 1) (Y ^ b - 1) ≤ (1 + x) ^ b - 1 := norm_pow_one_sub_le hr0 (W + 1) (hY _) b
        _ ≤ b * 2 ^ b * x := one_plus_x_pow_sub_le hx0 hx1 b
        _ ≤ K * 2 ^ K * x := mul_le_mul_of_nonneg_right (hmono b hb) hx0
    have hS : house_weighted_sum ν r (W + 1) S ≤ K * (A * r * 2 ^ K * 2 ^ K) := by
      refine (truncated_norm_finset_sum_le hr0 (W + 1) _ _).trans ?_
      have log_height_bound : ∀ i ∈ L, house_weighted_sum ν r (W + 1) (C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) ≤
          A * r * 2 ^ K * 2 ^ K := by
        intro i hi
        rw [show C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i = C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) by ring]
        have finite_set_x : house_weighted_sum ν r W (Y ^ f i) ≤ 2 ^ K :=
          (truncated_norm_pow_le hr0 hν W (hY W) (f i)).trans (hpow2 hx0 hx1 _ (hf i hi))
        have h_deg_le : house_weighted_sum ν r W ((1 + P) ^ g i) ≤ 2 ^ K :=
          (truncated_norm_pow_le hr0 hν W hP1 (g i)).trans (hpow2 h_delta_nonneg hδ1 _ (hg i hi))
        have H_product_rule : house_weighted_sum ν r W (Y ^ f i * (1 + P) ^ g i) ≤ 2 ^ K * 2 ^ K :=
          (truncated_norm_mul_le hr0 W _ _).trans (mul_le_mul finite_set_x h_deg_le (house_weighted_sum_nonneg hr0 W _) (by positivity))
        calc house_weighted_sum ν r (W + 1) (C (c i) * (X ^ e i * (Y ^ f i * (1 + P) ^ g i)))
            ≤ ν (c i) * house_weighted_sum ν r (W + 1) (X ^ e i * (Y ^ f i * (1 + P) ^ g i)) :=
              truncated_weighted_norm_sum_smul_le hr0 _ _ _
          _ ≤ A * (r * (2 ^ K * 2 ^ K)) :=
              mul_le_mul (hc i hi) ((norm_mul_pow_X_succ_le hr0 hr1 W (he i hi) _).trans
                (mul_le_mul_of_nonneg_left H_product_rule hr0)) (house_weighted_sum_nonneg hr0 _ _) hA
          _ = A * r * 2 ^ K * 2 ^ K := by ring
      refine (Finset.sum_le_sum log_height_bound).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    have hQ : house_weighted_sum ν r (W + 1) ((Y ^ b - 1) - P * T - S) ≤
        K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K) :=
      (truncated_norm_sub_le hr0 _ _ _).trans (add_le_add ((truncated_norm_sub_le hr0 _ _ _).trans (add_le_add h_kappa_prop wronskian_vanishing_membership)) hS)
    rw [← hP]
    calc house_weighted_sum ν r (W + 1) (C t * ((Y ^ b - 1) - P * T - S))
        ≤ ν t * house_weighted_sum ν r (W + 1) ((Y ^ b - 1) - P * T - S) := truncated_weighted_norm_sum_smul_le hr0 _ _ _
      _ ≤ A * (K * 2 ^ K * x + δ * (K * (K * 2 ^ K * δ)) + K * (A * r * 2 ^ K * 2 ^ K)) :=
          mul_le_mul ht hQ (house_weighted_sum_nonneg hr0 _ _) hA
      _ ≤ δ := hineq

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.power_series_valuation_single_bound
