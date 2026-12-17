import Proofs.scalar_extension_lattices

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem ring_hom_cardinality_bounded_by_finite_rank (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* witt_vector_over_Zp P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* witt_vector_over_Zp P) ≃ (𝓞 𝔽 →ₐ[ℤ] witt_vector_over_Zp P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* witt_vector_over_Zp P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* witt_vector_over_Zp P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] witt_vector_over_Zp P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (witt_vector_over_Zp P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end bounded_height_framework_2.algebraic_number_theory_minkowski
