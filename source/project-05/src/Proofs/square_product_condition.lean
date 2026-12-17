module
public import Proofs.algebraic_height_squares

@[expose] public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

theorem square_product_condition_result : square_product_condition := by
  rintro c m - ⟨y, hy⟩ p hp pm_intertwining_2 hpc
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow (n := 2) (by
    rw [sq, ← hy]
    exact dvd_mul_of_dvd_right pm_intertwining_2 c)
  have hcop : IsCoprime ((p : ℤ) ^ 2) c :=
    ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr hpc).pow_left
  exact hcop.dvd_of_dvd_mul_right (by
    rw [mul_comm, hy, ← sq]
    exact pow_dvd_pow_of_dvd hpy 2)

end valuation_height_bounds_4.diophantine_square_bounded_propositions
