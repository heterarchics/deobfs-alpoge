module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4

open IntermediateField

private theorem field_automorphism_extension_to_complex {K : Type} [Field K] [Algebra K ℂ] (s : K ≃+* K) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ (algebraMap K ℂ a) = algebraMap K ℂ (s a) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K ℂ
  set F := adjoin K (Set.range ((↑) : B → ℂ))
  let e := hB.1.aevalEquivField
  let t : F ≃+* F := e.symm.toRingEquiv.trans
    ((IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv B s)).trans e.toRingEquiv)
  have := hB.isAlgebraic_field
  have : IsAlgClosure F ℂ := IsAlgClosure.mk Complex.isAlgClosed inferInstance
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ t, fun a => ?_⟩
  have hc : ∀ b : K, algebraMap K ℂ b =
      algebraMap F ℂ (e (algebraMap _ (FractionRing (MvPolynomial B K))
        (MvPolynomial.C b : MvPolynomial B K))) := by
    intro b
    simp [e, hB.1.aevalEquivField_algebraMap_apply_coe]
  rw [hc, IsAlgClosure.equivOfEquiv_algebraMap, hc]
  congr 1
  simp [t]

theorem exists_automorphism_powering_root_of_unity (p l : ℕ) [Fact p.Prime] (hl : l.Coprime p) :
    ∃ σ : ℂ ≃+* ℂ, σ (std_add_char_zmod p) = std_add_char_zmod p ^ l := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (std_add_char_zmod p) p := by
    have h := ZMod.stdAddChar_coe (N := p) 1
    simp only [Int.cast_one, mul_one] at h
    rw [std_add_char_zmod, h]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := std_add_char_zmod p
  set E := ℚ⟮ζ⟯
  have : IsCyclotomicExtension {p} ℚ E := by
    change IsCyclotomicExtension {p} ℚ E.toSubalgebra
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.tower_top (A := ℚ) (hζ.isIntegral hp.pos)).isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  set zeta_elem : E := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
  have h_prim_root_2 : IsPrimitiveRoot zeta_elem p := by
    rwa [← IsPrimitiveRoot.coe_submonoidClass_iff]
  have neg_vec_tau_bound : IsPrimitiveRoot (zeta_elem ^ l) p := h_prim_root_2.pow_of_coprime l hl
  have hirr := Polynomial.cyclotomic.irreducible_rat hp.pos
  let f : E ≃ₐ[ℚ] E := (h_prim_root_2.powerBasis ℚ).equivOfMinpoly (neg_vec_tau_bound.powerBasis ℚ) (by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
      ← h_prim_root_2.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← neg_vec_tau_bound.minpoly_eq_cyclotomic_of_irreducible hirr])
  have hf : f zeta_elem = zeta_elem ^ l := by
    have := (h_prim_root_2.powerBasis ℚ).equivOfMinpoly_gen (neg_vec_tau_bound.powerBasis ℚ) (by
      rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen,
        ← h_prim_root_2.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← neg_vec_tau_bound.minpoly_eq_cyclotomic_of_irreducible hirr])
    simpa only [IsPrimitiveRoot.powerBasis_gen] using this
  obtain ⟨σ, hσ⟩ := field_automorphism_extension_to_complex f.toRingEquiv
  refine ⟨σ, ?_⟩
  have := hσ zeta_elem
  simpa [hf] using this

end valuation_height_bounds_4
