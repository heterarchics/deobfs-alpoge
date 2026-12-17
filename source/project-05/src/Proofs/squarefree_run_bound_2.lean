module
public import Proofs.squarefree_gap_density_5

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

theorem squarefree_run_length_bound_squarefree_gap_density_3 : squarefree_run_length_bound_squarefree_gap_density_2 := by
  intro m t hm h_defect_zero
  obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  by_contra hle
  have hsq := h_defect_zero (p - m) (by omega) (by omega)
  rw [show m + (p - m) = p by omega] at hsq
  exact hsq hp.squarefree

end bounded_height_framework.squarefree_gap_density
