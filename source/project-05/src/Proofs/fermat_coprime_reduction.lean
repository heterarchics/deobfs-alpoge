module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem fermat_coprime_reduction_equal_sums_powers_main_2 : fermat_coprime_reduction_equal_sums_powers_main_3 := by
  intro N x y z hN hx hy h
  obtain ⟨g, X, Y, hg, hXY, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  have hdvd : g ∣ z := by
    rw [← Nat.pow_dvd_pow_iff valuation_bound_submodule_2, ← h, mul_pow, mul_pow]
    exact Dvd.dvd.add (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
  obtain ⟨Z, rfl⟩ := hdvd
  refine ⟨X, Y, Z, Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_right hy, hXY, ?_⟩
  have h_g_le_n : 0 < g ^ N := pow_pos hg N
  rw [mul_pow, mul_pow, mul_pow, mul_comm (X ^ N), mul_comm (Y ^ N), ← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left h_g_le_n h

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
