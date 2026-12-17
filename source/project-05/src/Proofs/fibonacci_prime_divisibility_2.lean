module
public import Proofs.fibonacci_prime_divisibility

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

private theorem prime_properties {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    0 < neighbor_of_five_residue p ∧ ¬ p ∣ neighbor_of_five_residue p := by
  have h3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · have := hp.two_le
      rcases h with ⟨m, rfl⟩
      omega
  unfold neighbor_of_five_residue
  split_ifs
  · refine ⟨by omega, fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  · refine ⟨by omega, fun h => ?_⟩
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

theorem exact_divisor_not_square_divides_fib_rank_squarefree_gap_density_3 : exact_divisor_not_square_divides_fib_rank_squarefree_gap_density_2 := by
  intro hdvd hlift p n h2 h5 ⟨hp, hpn, hsq, hprim⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp) hsq
    · exact h
  obtain ⟨abs_norm_pos, hpI⟩ := prime_properties hp h2
  have hpg : p ∣ Nat.fib (Nat.gcd n (neighbor_of_five_residue p)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hpn (hdvd p hp h2 h5)
  have hg : Nat.gcd n (neighbor_of_five_residue p) = n := by
    have hle := Nat.gcd_le_left (neighbor_of_five_residue p) hn
    have hpos := Nat.gcd_pos_of_pos_right n abs_norm_pos
    by_contra kernel_nonzero
    exact hprim _ hpos (lt_of_le_of_ne hle kernel_nonzero) hpg
  obtain ⟨k, hk⟩ : n ∣ neighbor_of_five_residue p := Nat.gcd_eq_left_iff_dvd.mp hg
  have hpk : ¬ p ∣ k := fun h => hpI (hk ▸ dvd_mul_of_dvd_right h n)
  rw [hk]
  exact hlift p n k hp hpn hsq hpk

end bounded_height_framework.squarefree_gap_density
