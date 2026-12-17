import Proofs.galois_discriminant_divisibility

section

noncomputable section
open NumberField Module

namespace multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.discriminant_prime_bound
open malle_conjecture_number_field_counting

theorem discriminant_natAbs_bound (dvd : discr_divides_m_power) (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) :
    (discr K).natAbs ≤ m ^ (finrank ℚ K ^ 2 + 1) := by
  have hd : (discr K).natAbs ∣ m ^ finrank ℚ K ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr (dvd K m hm h)
    simpa [Int.natAbs_pow] using this
  calc (discr K).natAbs ≤ m ^ finrank ℚ K ^ 2 := Nat.le_of_dvd (pow_pos hm _) hd
    _ ≤ m ^ (finrank ℚ K ^ 2 + 1) := Nat.pow_le_pow_right hm (Nat.le_succ _)

end multivariate_polynomial_homogeneous.valuation_radical_condition.galois_discriminant_divisibility.discriminant_prime_bound
