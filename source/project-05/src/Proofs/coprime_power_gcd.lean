module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace prime_divides_power

theorem prime_divides_power_implies_divides_base {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end prime_divides_power

open prime_divides_power in
theorem gcd_of_signed_powers_is_one_equal_sums_powers_main_2 : prime_divides_power := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with boolean_component_weight
  set g := Finset.univ.gcd v with hg
  have house_nonneg_house_function_and_theta_polynomials : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have h_p_dvd_g : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => h_p_dvd_g.trans (hdvd i)
    exact hcop p (prime_divides_power_implies_divides_base hp (Or.inl rfl) (key 0)) (prime_divides_power_implies_divides_base hp (Or.inl rfl) (key 1))
      (prime_divides_power_implies_divides_base hp (Or.inr rfl) (key 2)) (prime_divides_power_implies_divides_base hp (Or.inr rfl) (key 3))
  omega

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
