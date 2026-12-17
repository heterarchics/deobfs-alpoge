import Proofs.scalar_extension_lattices

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma ring_of_integers_char_zero (P : Nat.Primes) : CharZero (witt_vector_over_Zp P) := by
  refine ⟨fun m n h => ?_⟩
  have hf : Function.Injective (WittVector.map (algebraMap (ZMod P) _) : WittVector P (ZMod P) → witt_vector_over_Zp P) :=
    WittVector.map_injective _ (algebraMap (ZMod P) _).injective
  apply Nat.cast_injective (R := ℤ_[(P : ℕ)])
  apply (WittVector.equiv (P : ℕ)).symm.injective
  apply hf
  simpa only [map_natCast] using h

private lemma charpoly_of_mul_map_eq_minpoly (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (algebraMap ℤ ℚ) = minpoly ℚ (θ : 𝔽) := by
  set χ := (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly with w_def_x
  have hχ : χ.Monic := LinearMap.charpoly_monic _
  have bounded_integral_power_and_root : aeval θ χ = 0 := by
    have h := LinearMap.aeval_self_charpoly (LinearMap.mul ℤ (𝓞 𝔽) θ)
    have h' : Algebra.lmul ℤ (𝓞 𝔽) (aeval θ χ) = 0 := by
      rw [← aeval_algHom_apply]
      exact h
    simpa using congrArg (fun g => g 1) h'
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hχ.map _) ?_ ?_
  · apply minpoly.dvd
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, bounded_integral_power_and_root, map_zero]
  · rw [hχ.natDegree_map, LinearMap.charpoly_natDegree, RingOfIntegers.rank, hθ]

theorem root_gives_ring_homomorphism (P : Nat.Primes) (θ : 𝓞 𝔽) (hθ : (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽)
    (β : witt_vector_over_Zp P) (hβ : aeval β (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = 0) : ∃ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, τ θ = β := by
  have := ring_of_integers_char_zero P
  let L := FractionRing (witt_vector_over_Zp P)
  have hint : IsIntegral ℚ (θ : 𝔽) := Algebra.IsIntegral.isIntegral _
  have htop : Algebra.adjoin ℚ {(θ : 𝔽)} = ⊤ := by
    have h1 : IntermediateField.adjoin ℚ {(θ : 𝔽)} = ⊤ :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : 𝔽)).2 hθ
    rw [← IntermediateField.adjoin_toSubalgebra, h1, IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hint htop
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint htop
  have h_lattice_closed_2 : aeval (algebraMap (witt_vector_over_Zp P) L β) (minpoly ℚ pb.gen) = 0 := by
    rw [hgen, ← charpoly_of_mul_map_eq_minpoly θ hθ, aeval_def, eval₂_map,
      Subsingleton.elim ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L), ← aeval_def,
      aeval_algebraMap_apply, hβ, map_zero]
  let φ : 𝔽 →ₐ[ℚ] L := pb.lift _ h_lattice_closed_2
  have h_comp_eq_aeval : φ θ = algebraMap (witt_vector_over_Zp P) L β := by
    rw [← hgen]
    exact pb.lift_gen _ h_lattice_closed_2
  have hmem : ∀ x : 𝓞 𝔽, ∃ w : witt_vector_over_Zp P, algebraMap (witt_vector_over_Zp P) L w = φ x := by
    intro x
    obtain ⟨p, hp, hpx⟩ := RingOfIntegers.isIntegral_coe x
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨p.map (Int.castRingHom (witt_vector_over_Zp P)), hp.map _, ?_⟩
    have h := Polynomial.hom_eval₂ p (algebraMap ℤ 𝔽) (φ : 𝔽 →+* L) (x : 𝔽)
    rw [hpx, map_zero] at h
    rw [eval₂_map, Subsingleton.elim ((algebraMap (witt_vector_over_Zp P) L).comp (Int.castRingHom (witt_vector_over_Zp P)))
      ((φ : 𝔽 →+* L).comp (algebraMap ℤ 𝔽))]
    exact h.symm
  choose g hg using hmem
  have inj := IsFractionRing.injective (witt_vector_over_Zp P) L
  refine ⟨{ toFun := g,
             map_one' := inj (by rw [hg]; simp),
             map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg]; simp),
             map_zero' := inj (by rw [hg]; simp),
             map_add' := fun x y => inj (by rw [map_add, hg, hg, hg]; simp) }, inj ?_⟩
  change algebraMap (witt_vector_over_Zp P) L (g θ) = _
  rw [hg, h_comp_eq_aeval]

end bounded_height_framework_2.algebraic_number_theory_minkowski
