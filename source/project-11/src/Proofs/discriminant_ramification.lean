import Proofs.number_field_counting_bounds_3

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open NumberField Module malle_conjecture_number_field_counting

namespace discr_divisibility_subset

theorem discr_divisibility_subset_2 (d D : ℕ) :
    {K : finite_dim_number_field | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} ⊆
      {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ D} := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

end discr_divisibility_subset

theorem ramified_primes_implies_exact_discriminant_counting : prop_number_field_counting_bounds_2_3 := by
  intro C hC d g D hD
  obtain ⟨hfin, hcard⟩ := hC d g D hD
  have hsub := discr_divisibility_subset.discr_divisibility_subset_2 d D
  exact ⟨hfin.subset hsub, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub hfin)) hcard⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
