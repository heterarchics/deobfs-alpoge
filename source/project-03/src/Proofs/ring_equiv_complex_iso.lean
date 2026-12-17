module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private def mv_polynomial_ring_equiv_of_complex_equiv {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def quotient_ring_equiv_of_complex_equiv {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (mv_polynomial_ring_equiv_of_complex_equiv φ) (by congr 1)

private lemma aeval_commutes_with_quotient_equiv {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (quotient_ring_equiv_of_complex_equiv φ I ∘ v) F =
      quotient_ring_equiv_of_complex_equiv φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (quotient_ring_equiv_of_complex_equiv φ I ∘ v)).toRingHom =
      ((quotient_ring_equiv_of_complex_equiv φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, quotient_ring_equiv_of_complex_equiv,
        Ideal.quotientEquiv_mk]
      simp [mv_polynomial_ring_equiv_of_complex_equiv]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_3 : algebraic_independence_preserved_under_ring_iso_gaussian_theta_transformations_2 := by
  intro ι _ φ I n ⟨v, boolean_component_weight⟩
  refine ⟨quotient_ring_equiv_of_complex_equiv φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [aeval_commutes_with_quotient_equiv, map_eq_zero_iff _ (quotient_ring_equiv_of_complex_equiv φ I).injective] at hF
  have h0 := boolean_component_weight.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end bounded_height_framework.gaussian_theta_transformations
