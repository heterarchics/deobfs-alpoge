import Proofs.elliptic_curve_dual_construction
import Proofs.adelic_ring_functoriality

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.Dual

open CategoryTheory Limits AlgebraicGeometry TensorProduct NumberField smooth_frame_approximation_height_bounds smooth_frame_approximation_height_bounds.functoriality_adelic_ring

namespace admissible_base_change

theorem scheme_germ_function_field_compat {F : Type} [Field F] {X : Scheme} (f : X ⟶ Spec (.of F)) [IsIntegral X]
    [Nonempty (⊤ : X.Opens)] (V : X.Opens) [Nonempty V] (c : Γ(Spec (.of F), ⊤)) :
    X.germToFunctionField V (f.appLE ⊤ V (by simp) c) = X.germToFunctionField ⊤ (f.appTop c) := by
  simp only [Scheme.germToFunctionField, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]
  rfl


theorem admissible_ring_hom_lifts {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    (a : L →+* L') (A : geometrically_integral_proper_over_spec L) :
    ∃ ψ : A.functionField_abelian_scheme_morphisms →+* (map_graded_complex a A).functionField_abelian_scheme_morphisms,
      commuting_square_compatible a (algebraMap L _) (algebraMap L' _) ψ := by
  letI : Algebra L L' := a.toAlgebra
  set X := A.toOver.left
  set f : X ⟶ Spec (.of L) := A.toOver.hom
  let y : Spec (.of L') ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L L'))
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  let φ : CommRingCat.of L ⟶ Γ(X, V) := (Scheme.ΓSpecIso (.of L)).inv ≫ f.appLE ⊤ V (by simp)
  have hsq : hV.fromSpec ≫ f = Spec.map φ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hV (by simp),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  letI : Algebra L Γ(X, V) := φ.hom.toAlgebra
  have hE (c : L) : algebraMap L A.functionField_abelian_scheme_morphisms c =
      algebraMap Γ(X, V) A.functionField_abelian_scheme_morphisms (algebraMap L Γ(X, V) c) := (scheme_germ_function_field_compat f V _).symm
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have morphism_evaluation_at_points : IsIntegral (pullback f y) :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ y
  have hout := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct L Γ(X, V) L')).flip
  have hφ : CommRingCat.ofHom (algebraMap L Γ(X, V)) = φ := rfl
  let k : Spec (.of (Γ(X, V) ⊗[L] L')) ⟶ pullback f y :=
    pullback.lift
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ hV.fromSpec)
      (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom))
      (by rw [Category.assoc, hsq, ← hφ]; exact hout.w.symm)
  have hleft : IsPullback k (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
      (pullback.fst f y) hV.fromSpec := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f y).flip
    rw [pullback.lift_snd, hsq, ← hφ]
    exact hout
  have : IsOpenImmersion k :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hleft.flip inferInstance
  have : IsIntegral (Spec (.of (Γ(X, V) ⊗[L] L'))) := isIntegral_of_isOpenImmersion k
  have : IsDomain (Γ(X, V) ⊗[L] L') := (affine_isIntegral_iff _).mp this
  have hk : k ≫ pullback.snd f y =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := pullback.lift_snd _ _ _
  have hgen : k (genericPoint (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L')))) =
      genericPoint (pullback f y : Scheme) :=
    genericPoint_eq_of_isOpenImmersion k
  let e : (pullback f y).functionField ≅ (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    (pullback f y).presheaf.stalkCongr (.of_eq hgen.symm) ≪≫
      asIso (k.stalkMap (genericPoint (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L')))))
  have : IsDomain (CommRingCat.of (Γ(X, V) ⊗[L] L')) := inferInstance
  letI : Algebra (CommRingCat.of (Γ(X, V) ⊗[L] L')) (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    instAlgebraCarrierFunctionFieldSpec _
  have : IsFractionRing (CommRingCat.of (Γ(X, V) ⊗[L] L'))
      (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    functionField_isFractionRing_of_affine _
  let inverse_complexity_factor : (map_graded_complex a A).functionField_abelian_scheme_morphisms ≃+* (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField :=
    e.commRingCatIsoToRingEquiv
  let lattice_height_bound : (CommRingCat.of (Γ(X, V) ⊗[L] L')) →+* (map_graded_complex a A).functionField_abelian_scheme_morphisms :=
    inverse_complexity_factor.symm.toRingHom.comp
      (algebraMap (CommRingCat.of (Γ(X, V) ⊗[L] L')) (Spec (CommRingCat.of (Γ(X, V) ⊗[L] L'))).functionField)
  have hθ₀ : Function.Injective lattice_height_bound :=
    inverse_complexity_factor.symm.injective.comp (IsFractionRing.injective (CommRingCat.of (Γ(X, V) ⊗[L] L')) _)
  have subfield_top : Subfield.closure (Set.range lattice_height_bound) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := (CommRingCat.of (Γ(X, V) ⊗[L] L')))
      (inverse_complexity_factor z)
    have hz : z = lattice_height_bound p / lattice_height_bound q := by
      apply inverse_complexity_factor.injective
      simp [lattice_height_bound, map_div₀, hpq]
    rw [hz]
    exact div_mem (Subfield.subset_closure ⟨p, rfl⟩) (Subfield.subset_closure ⟨q, rfl⟩)
  have h_map_tensor (c : L') : lattice_height_bound (1 ⊗ₜ c) = algebraMap L' (map_graded_complex a A).functionField_abelian_scheme_morphisms c := by
    change inverse_complexity_factor.symm _ = _
    rw [RingEquiv.symm_apply_eq]
    have hAlg : algebraMap L' (map_graded_complex a A).functionField_abelian_scheme_morphisms c = (pullback f y).presheaf.germ ⊤
        (genericPoint (pullback f y : Scheme)) trivial
        ((pullback.snd f y).appTop ((Scheme.ΓSpecIso (.of L')).inv c)) := rfl
    change _ = e.hom (algebraMap L' (map_graded_complex a A).functionField_abelian_scheme_morphisms c)
    rw [hAlg]
    change _ = k.stalkMap (genericPoint _)
      ((pullback f y).presheaf.stalkSpecializes (Inseparable.of_eq hgen.symm).ge _)
    erw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply]
    have h1 : k.app ⊤ ((pullback.snd f y).appTop ((Scheme.ΓSpecIso (.of L')).inv c)) =
        (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of L')).inv c) := by
      rw [← hk]
      rfl
    have h2 : (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of L')).inv c) = (Scheme.ΓSpecIso (.of (Γ(X, V) ⊗[L] L'))).inv (1 ⊗ₜ c) :=
      (congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := L) (A := Γ(X, V)) (B := L')).toRingHom))).symm
    rw [h1]
    erw [h2]
    rfl
  let θ : L' ⊗[L] Γ(X, V) →+* (map_graded_complex a A).functionField_abelian_scheme_morphisms :=
    lattice_height_bound.comp (Algebra.TensorProduct.comm L L' Γ(X, V)).toRingEquiv.toRingHom
  have hθ : Function.Injective θ := hθ₀.comp (Algebra.TensorProduct.comm L L' _).injective
  have theta_property : Subfield.closure (Set.range θ) = ⊤ := by
    rw [← subfield_top]
    congr 1
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(Algebra.TensorProduct.comm L L' _).symm t, by simp [θ]⟩
  obtain ⟨ψ, hψ⟩ := extension_of_ring_hom_from_tensor hE θ hθ theta_property
  have hc : θ.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap L' (map_graded_complex a A).functionField_abelian_scheme_morphisms := by
    ext c
    exact h_map_tensor c
  exact ⟨ψ, hc ▸ hψ⟩

def admissible_base_change_2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
    {A : geometrically_integral_proper_over_spec K} (𝒩 : smooth_model_structure A (𝓞 K)) : smooth_model_structure (map_graded_complex a A) (𝓞 L) := by
  haveI := 𝒩.smooth
  haveI := 𝒩.separated
  haveI := 𝒩.quasi_compact_hyp
  let z : Spec (.of (𝓞 L)) ⟶ Spec (.of (𝓞 K)) := Spec.map (CommRingCat.ofHom (RingOfIntegers.mapRingHom a))
  let y : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom a)
  have hyz : y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)) ≫ z := by
    simp only [y, z, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have sigma_tendsto_at_top : IsPullback (pullback.fst A.toOver.hom y ≫ 𝒩.build_monic_poly) (pullback.snd A.toOver.hom y) 𝒩.hom
      (y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) :=
    (IsPullback.of_hasPullback A.toOver.hom y).paste_horiz 𝒩.isPullback
  have hw : (pullback.fst A.toOver.hom y ≫ 𝒩.build_monic_poly) ≫ 𝒩.hom =
      (pullback.snd A.toOver.hom y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L))) ≫ z := by
    simpa only [Category.assoc, hyz] using sigma_tendsto_at_top.w
  exact
    { left := pullback 𝒩.hom z
      hom := pullback.snd 𝒩.hom z
      smooth := inferInstance
      separated := inferInstance
      quasi_compact_hyp := inferInstance
      build_monic_poly := pullback.lift (pullback.fst A.toOver.hom y ≫ 𝒩.build_monic_poly)
        (pullback.snd A.toOver.hom y ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 L) L)))
        hw
      isPullback := by
        refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback 𝒩.hom z)
        convert sigma_tendsto_at_top using 1 <;>
          first
          | exact pullback.lift_fst _ _ hw
          | exact heq_of_eq (pullback.lift_fst _ _ hw)
          | exact hyz.symm
          | exact heq_of_eq hyz.symm
          | rfl
          | exact HEq.rfl }

theorem admissible_base_change_proper {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (a : K →+* L) {A : geometrically_integral_proper_over_spec K} (𝒩 : smooth_model_structure A (𝓞 K)) [IsProper 𝒩.hom] :
    IsProper (admissible_base_change_2 a 𝒩).hom :=
  inferInstanceAs (IsProper (pullback.snd 𝒩.hom _))

end admissible_base_change

open admissible_base_change in
theorem dual_assembly : admissible_base_change := by
  intro K L _ _ _ _ a A ⟨𝒩, h_up_result⟩
  obtain ⟨ψ, hψ⟩ := admissible_ring_hom_lifts a A
  exact ⟨map_graded_complex a A, ψ, hψ, admissible_base_change_2 a 𝒩, admissible_base_change_proper a 𝒩⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
