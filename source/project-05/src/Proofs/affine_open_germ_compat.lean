module
public import Proofs.wronskian_valuation_extension_2
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace affine_open_ring_hom

private def section_ring_hom {k : Type} [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) :
    k →+* Γ(V.X, U.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ U.1 le_top).hom

private theorem affine_open_ring_hom_finite_type {k : Type} [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (U : V.X.affineOpens) :
    (section_ring_hom V U).FiniteType := by
  have h : (V.toBase.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType V.toBase inferInstance
      ⟨⊤, isAffineOpen_top _⟩ U le_top
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)

private theorem germ_to_function_field_comp_algebra_map {k : Type} [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k)
    (U : V.X.affineOpens) [Nonempty U.1] :
    (V.X.germToFunctionField U.1).hom.comp (section_ring_hom V U) = algebraMap k V.K := by
  rw [V.algebraMap_eq, section_ring_hom, ← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res]
  rfl

end affine_open_ring_hom

open affine_open_ring_hom in
theorem germ_to_function_field_statement : affine_open_ring_hom := by
  intro k _ V U ⟨x, hx⟩
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  let _ : Algebra k Γ(V.X, U.1) := (section_ring_hom V U).toAlgebra
  have hft : Algebra.FiniteType k Γ(V.X, U.1) := affine_open_ring_hom_finite_type V U
  obtain ⟨s, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let φ : Γ(V.X, U.1) →ₐ[k] V.K :=
    { (V.X.germToFunctionField U.1).hom with
      commutes' := fun c => congrArg (· c) (germ_to_function_field_comp_algebra_map V U) }
  refine ⟨s, fun i => φ (F (MvPolynomial.X i)), fun f => ?_⟩
  rw [← range_membership_iff_pointwise_condition U.2, Algebra.adjoin_range_eq_range_aeval]
  have hFa : F = MvPolynomial.aeval fun i => F (MvPolynomial.X i) :=
    MvPolynomial.algHom_ext fun i => by simp
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := hF a
    refine ⟨p, ?_⟩
    change MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p = φ (F p)
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]
  · rintro ⟨p, rfl⟩
    refine ⟨F p, ?_⟩
    change φ (F p) = MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]

end bounded_height_framework.distance_completeness
