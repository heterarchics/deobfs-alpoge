import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace smooth_reduced_bundle

open CategoryTheory



theorem formally_unramified_flat_finite_implies_reduced (P S : Type) [CommRing P] [IsDomain P] [CommRing S] [Algebra P S]
    [Module.Flat P S] [Algebra.FormallyUnramified P S] [Algebra.FiniteType P S] : IsReduced S := by
  let L := FractionRing P
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : S →ₐ[P] L ⊗[P] S) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective P L)
  have : Algebra.FormallyUnramified L (L ⊗[P] S) := inferInstance
  have : Algebra.EssFiniteType L (L ⊗[P] S) := inferInstance
  have : IsReduced (L ⊗[P] S) := Algebra.FormallyUnramified.isReduced_of_field L _
  exact isReduced_of_injective _ hinj

theorem standard_smooth_implies_reduced (R S : Type) [CommRing R] [IsDomain R] [CommRing S] (f : R →+* S)
    (hf : f.IsStandardSmooth) : IsReduced S := by
  obtain ⟨n, g, -, hg⟩ := hf.exists_etale_mvPolynomial
  let := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin n) R) S := hg
  exact formally_unramified_flat_finite_implies_reduced (MvPolynomial (Fin n) R) S

theorem smooth_over_field_implies_reduced_smooth_implies_reduced {K : Type} [Field K] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of K)) [Smooth f] :
    IsReduced Y := by
  refine @isReduced_of_isReduced_stalk Y fun y => ?_
  obtain ⟨U, hU, V, hV, hy, e, h⟩ := Smooth.exists_isStandardSmooth f y
  have : Nonempty U := ⟨⟨f y, e hy⟩⟩
  have : IsDomain Γ(Spec (.of K), U) := IsIntegral.component_integral U
  have : IsReduced Γ(Y, V) := standard_smooth_implies_reduced _ _ _ h
  let := (Y.presheaf.germ V y hy).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨y, hy⟩
  exact isReduced_localizationPreserves (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Y.presheaf.stalk y) ‹_›

theorem smooth_implies_geometrically_reduced {R : Type} [CommRing R] {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) [Smooth t] :
    GeometricallyReduced t := by
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  have : Smooth snd := MorphismProperty.of_isPullback h inferInstance
  exact smooth_over_field_implies_reduced_smooth_implies_reduced snd

end smooth_reduced_bundle

theorem smooth_reduced_bundle : scheme_prop_h := by
  intro hK hD F _ _ C O hO cone_satisfaction
  obtain ⟨𝒳, t, i, aeval_homogeneous_scaling_span_integrality_transcendence, hpr, hpb⟩ := cone_satisfaction
  have h_discrete_val_ring : IsDiscreteValuationRing O := (hD F O hO).1
  obtain ⟨-, hint, -⟩ := hK.dvr_faltings_data F C O 𝒳 t i aeval_homogeneous_scaling_span_integrality_transcendence hpb
  have hdim : SmoothOfRelativeDimension 1 t := hK.smooth_dim1_prop F C O 𝒳 t i aeval_homogeneous_scaling_span_integrality_transcendence hpb
  have : Smooth t := aeval_homogeneous_scaling_span_integrality_transcendence
  refine ⟨𝒳, hint, t, i, hpr, smooth_reduced_bundle.smooth_implies_geometrically_reduced t, hpb, fun y => ?_, ?_⟩
  · obtain ⟨U, hU, V, hV, hy, e, hss⟩ := hdim.exists_isStandardSmoothOfRelativeDimension y
    have hg : genericPoint 𝒳 ∈ V :=
      ((genericPoint_spec 𝒳).mem_open_set_iff V.isOpen).mpr ⟨y, trivial, hy⟩
    let alg : Algebra Γ(Spec (.of O), U) Γ(𝒳, V) := (t.appLE U V e).hom.toAlgebra
    have hss' : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of O), U) Γ(𝒳, V) := hss
    obtain ⟨δ, hδ, h_deformation⟩ := hK.resultant_jacobian_embedding _ _ hss'
    let iterated_derivation_tensor_map : Γ(𝒳, V) →+* 𝒳.functionField := (𝒳.presheaf.germ V _ hg).hom
    let Ω' := Ω[𝒳.functionField⁄Base t]
    let power_bound_formula : Module Γ(𝒳, V) Ω' := Module.compHom Ω' iterated_derivation_tensor_map
    let A_j_le_F : Module Γ(Spec (.of O), U) Ω' :=
      Module.compHom Ω' (iterated_derivation_tensor_map.comp (algebraMap Γ(Spec (.of O), U) Γ(𝒳, V)))
    have : IsScalarTower Γ(Spec (.of O), U) Γ(𝒳, V) Ω' := ⟨fun a b m => by
      show iterated_derivation_tensor_map (a • b) • m = iterated_derivation_tensor_map (algebraMap Γ(Spec (.of O), U) Γ(𝒳, V) a) • (iterated_derivation_tensor_map b • m)
      rw [Algebra.smul_def, map_mul, mul_smul]⟩
    have hc : ∀ a : Γ(Spec (.of O), U), ∃ r : Base t, iterated_derivation_tensor_map (algebraMap Γ(Spec (.of O), U) Γ(𝒳, V) a) =
        algebraMap (Base t) 𝒳.functionField r := by
      intro a
      refine ⟨(Spec (.of O)).presheaf.germ U _ (e hg) a, ?_⟩
      change (𝒳.presheaf.germ V _ hg).hom ((t.appLE U V e).hom a) =
        (t.stalkMap _).hom (((Spec (.of O)).presheaf.germ U _ (e hg)).hom a)
      refine Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply t U (genericPoint 𝒳) (e hg) a).symm
      exact 𝒳.presheaf.germ_res_apply (CategoryTheory.homOfLE e) _ hg _
    let d : Derivation Γ(Spec (.of O), U) Γ(𝒳, V) Ω' :=
      { toFun := fun b => D (Base t) 𝒳.functionField (iterated_derivation_tensor_map b)
        map_add' := fun a b => by simp
        map_smul' := fun a b => by
          show D _ _ (iterated_derivation_tensor_map (a • b)) = iterated_derivation_tensor_map (algebraMap Γ(Spec (.of O), U) Γ(𝒳, V) a) • D _ _ (iterated_derivation_tensor_map b)
          obtain ⟨r, hr⟩ := hc a
          rw [Algebra.smul_def, map_mul, Derivation.leibniz, hr,
            (D (Base t) 𝒳.functionField).map_algebraMap, smul_zero, add_zero]
        map_one_eq_zero' := by simp
        leibniz' := fun a b => by
          show D _ _ (iterated_derivation_tensor_map (a * b)) = iterated_derivation_tensor_map a • D _ _ (iterated_derivation_tensor_map b) + iterated_derivation_tensor_map b • D _ _ (iterated_derivation_tensor_map a)
          rw [map_mul, Derivation.leibniz] }
    have h1 : (1 : Γ(𝒳, V)) ∈ Submodule.span Γ(𝒳, V) (Set.range δ) := by
      change (1 : Γ(𝒳, V)) ∈ Ideal.span (Set.range δ)
      rw [h_deformation]; trivial
    obtain ⟨c, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    have h_basis_ext := hK.cramer _ _ δ hδ Ω' d
    refine ⟨V, c.sum fun j x => x • d j, hy, U, e, hg, hV, hU, δ, hδ, ?_, fun a => ?_⟩
    · have : Subsingleton (Γ(𝒳, V) ⧸ Ideal.span (Set.range δ)) :=
        Ideal.Quotient.subsingleton_iff.mpr h_deformation
      constructor
      infer_instance
    · change d a = δ a • c.sum fun j x => x • d j
      rw [Finsupp.smul_sum]
      conv_lhs => rw [← one_smul Γ(𝒳, V) (d a), ← hc1, Finsupp.sum, Finset.sum_smul]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, smul_comm (δ a), h_basis_ext a j, smul_smul]
  · intro k _ s
    rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero]
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => hp.2 ?_
    rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial

end bounded_height_framework.scheme_height_bounds.Scheme
