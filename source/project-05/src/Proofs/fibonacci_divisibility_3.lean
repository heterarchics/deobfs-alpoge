module
public import Proofs.fibonacci_prime_divisibility

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

private theorem fib_square_divisibility_transfer {p n k : ℕ} (hpn : p ∣ Nat.fib n)
    (hc : (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2])
    (transfer_prop_a : p ^ 2 ∣ Nat.fib (n * k)) :
    p ^ 2 ∣ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) := by
  have d1 : (p : ℤ) ^ 2 ∣ (Nat.fib n : ℤ) ^ 2 :=
    pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.2 hpn) 2
  have d2 : (p : ℤ) ^ 2 ∣ (Nat.fib (n * k) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.2 transfer_prop_a
  have d3 := dvd_add (dvd_trans d1 hc.dvd) d2
  rw [sub_add_cancel] at d3
  exact_mod_cast d3

private theorem prime_not_divides_fib_succ_power {p n j : ℕ} (hp : p.Prime) (hpn : p ∣ Nat.fib n) :
    ¬ p ∣ Nat.fib (n + 1) ^ j := by
  intro h
  have h1 := hp.dvd_of_dvd_pow h
  have hg : p ∣ Nat.gcd (Nat.fib n) (Nat.fib (n + 1)) := Nat.dvd_gcd hpn h1
  rw [(Nat.fib_coprime_fib_succ n).gcd_eq_one] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)

theorem congruence_implies_no_square_division_2 : congruence_implies_no_square_division := by
  intro h p n k hp hpn h_transfer hpk transfer_prop_a
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (dvd_zero p) hpk
    · exact hk
  have d := fib_square_divisibility_transfer hpn (h n k hk) transfer_prop_a
  obtain ⟨m, hm⟩ := hpn
  have pm_intertwining_2 : ¬ p ∣ m := by
    rintro ⟨l, rfl⟩
    exact h_transfer ⟨l, by rw [hm]; ring⟩
  rw [hm, show k * (p * m) * Nat.fib (n + 1) ^ (k - 1) = p * (k * m * Nat.fib (n + 1) ^ (k - 1)) by
    ring, pow_two] at d
  have d' := (Nat.mul_dvd_mul_iff_left hp.pos).1 d
  rcases hp.dvd_mul.1 d' with h1 | h1
  · rcases hp.dvd_mul.1 h1 with h2 | h2
    · exact hpk h2
    · exact pm_intertwining_2 h2
  · exact prime_not_divides_fib_succ_power hp ⟨m, hm⟩ h1

end bounded_height_framework.squarefree_gap_density
