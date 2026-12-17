module
public import Proofs.height_spectrum_wronskian

@[expose] public section

namespace valuation_height_bounds_4.derivation_fraction_ring_extension

theorem prime_ideal_quotient_field_witness : prime_ideal_quotient_field_exists_derivation_fraction_ring_extension := by
  intro m P hP
  let f : MvPolynomial (Fin m) ℚ →+* FractionRing (MvPolynomial (Fin m) ℚ ⧸ P) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk P)
  have hf (p : MvPolynomial (Fin m) ℚ) : f p = 0 ↔ p ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ ⧸ P) _)
  have := algebraRat.charZero (FractionRing (MvPolynomial (Fin m) ℚ ⧸ P))
  refine ⟨_, inferInstance, inferInstance, f.toRatAlgHom, ?_, fun z ↦ ?_⟩
  · ext p
    exact hf p
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℚ ⧸ P) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (R := MvPolynomial (Fin m) ℚ ⧸ P) hy, rfl⟩

end valuation_height_bounds_4.derivation_fraction_ring_extension
