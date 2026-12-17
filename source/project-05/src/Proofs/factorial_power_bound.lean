module
public import Proofs.radical_abc_bound
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace valuation_height_bounds_4

private theorem prime_square_not_divides_factorial {p n : ℕ} (hp : p.Prime) (hn : n < 2 * p) :
    ¬ p ^ 2 ∣ n.factorial := by
  have := Fact.mk hp
  have nonvanishing_log_representation : Nat.log p n < 2 :=
    Nat.log_lt_of_lt_pow' two_ne_zero (hn.trans_le (by nlinarith [hp.two_le]))
  have complex_sign_to_zmod2 : padicValNat p n.factorial = n / p := by
    simp [padicValNat_factorial nonvanishing_log_representation]
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero n), complex_sign_to_zmod2]
  have : n / p < 2 := Nat.div_lt_of_lt_mul (by linarith)
  omega

theorem factorial_perfect_power_bound_result : factorial_perfect_power_bound := by
  intro c z d n hd hc h
  by_contra! hle
  have hc1 : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  obtain ⟨p, hp, hlt, h_card_sum_2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpc : ¬ (p : ℤ) ∣ c := fun hdvd => by
    have := Nat.le_of_dvd hc1 (Int.ofNat_dvd_left.mp hdvd)
    omega
  have det_nonzero_2 : (p : ℤ) ∣ z := hpz.dvd_of_dvd_pow (n := d) <| h ▸
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpn)) c
  have hsq : (p : ℤ) ^ 2 ∣ c * n.factorial :=
    h ▸ (pow_dvd_pow_of_dvd det_nonzero_2 2).trans (pow_dvd_pow z hd)
  have hsq_sum := hpz.pow_dvd_of_dvd_mul_left 2 hpc hsq
  exact prime_square_not_divides_factorial (n := n) hp (by omega) (by exact_mod_cast hsq_sum)

end valuation_height_bounds_4
