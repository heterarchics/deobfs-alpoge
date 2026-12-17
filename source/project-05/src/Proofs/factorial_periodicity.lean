module
public import Proofs.squarefree_gap_density_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

private theorem factorial_shift_invariance (z n : ℕ) :
    squarefree_below_bound z (n + z.factorial ^ 2) ↔ squarefree_below_bound z n := by
  unfold squarefree_below_bound
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem pred_periodic_factorial_sq_proved : pred_periodic_factorial_sq := by
  intro z g m
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [minimal_squarefree_gap, e, factorial_shift_invariance]

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
