module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

theorem artin_hasse_identity_main : artin_hasse_identity := by
  intro p hp R _ a b
  have hsum : ∑ m ∈ Finset.Ioo 0 p, ((p.choose m / p : ℕ) : R) * a ^ m * b ^ (p - m) =
      ∑ m ∈ Finset.Ioo 0 p, a ^ m * b ^ (p - m) * ((p.choose m / p : ℕ) : R) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [fermat_quotient_sum, hsum, add_pow_prime_eq' hp]
  ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
