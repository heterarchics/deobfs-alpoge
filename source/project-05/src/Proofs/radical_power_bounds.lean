module
public import Proofs.smooth_number_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma radical_power_invariance_valuation_height_bounds_5_2 {y q : ℕ} (hq : q ≠ 0) : radical_diophantine_approximation_height_bounds (y ^ q) = radical_diophantine_approximation_height_bounds y := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow y hq]

private lemma radical_le_self_valuation_height_bounds_5_2 {y : ℕ} (hy : y ≠ 0) : radical_diophantine_approximation_height_bounds y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma radical_at_least_one_valuation_height_bounds_5_2 (y : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma exponent_log_bound {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have h_two_y_is_unit : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have y_hyp : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le h_two_y_is_unit) y_hyp
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem power_bound_from_smooth_bound_valuation_height_bounds_5_2 : power_bound_from_smooth_bound_valuation_height_bounds_5_3 := by
  intro κ C hR g hg k N y q hcop h_bit_decode_eq hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have valuation_bound_submodule_2 : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N valuation_bound_submodule_2 hcop h_bit_decode_eq
  rw [hN, radical_power_invariance_valuation_height_bounds_5_2 hq.ne'] at hb
  have h_b_le_n : y ^ q ≤ C g k * radical_diophantine_approximation_height_bounds y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * radical_diophantine_approximation_height_bounds y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (radical_at_least_one_valuation_height_bounds_5_2 y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (radical_le_self_valuation_height_bounds_5_2 hy0) _))
  exact (exponent_log_bound hy (h_b_le_n.trans hle)).le

end valuation_height_bounds_4
