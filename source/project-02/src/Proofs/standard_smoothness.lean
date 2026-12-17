import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



section section_name_5
open AlgebraicGeometry CategoryTheory RingHom

local instance local_instance :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
  HasRingHomProperty.instIsZariskiLocalAtSource

local instance h_local_instance :
    IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{0} 1) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _

theorem standard_smooth_implies_smooth_relative_dim_one {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (O : X.Opens)
    (hU : IsAffineOpen U) (hO : IsAffineOpen O) (e : O ≤ f ⁻¹ᵁ U)
    (hf : IsStandardSmoothOfRelativeDimension 1 (f.appLE U O e).hom) :
    SmoothOfRelativeDimension 1 (f.resLE U O e) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine O.toScheme := hO
  rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)]
  have : (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 1))).RespectsIso :=
    toMorphismProperty_respectsIso_iff.mp <|
      (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension 1)).respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff
    (toMorphismProperty (Locally (IsStandardSmoothOfRelativeDimension 1)))
    (arrowResLEAppIso f U O e)).mpr
      (locally_of isStandardSmoothOfRelativeDimension_respectsIso _ hf)

theorem standard_smooth_composition_localization {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] (r : B) [IsLocalization.Away r C]
    (h : Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away r)) :
    IsStandardSmoothOfRelativeDimension 1 ((algebraMap B C).comp (algebraMap A B)) := by
  rw [← isStandardSmoothOfRelativeDimension_algebraMap] at h
  convert isStandardSmoothOfRelativeDimension_respectsIso.1 _
    (IsLocalization.algEquiv (.powers r) (Localization.Away r) C).toRingEquiv h
  ext a
  simp [IsScalarTower.algebraMap_apply A B (Localization.Away r)]

theorem local_standard_smooth_implies_smooth_restriction {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (H : ∀ x ∈ f ⁻¹ᵁ V, ∃ (U : Y.Opens) (_ : IsAffineOpen U) (O : X.Opens) (_ : IsAffineOpen O)
      (e : O ≤ f ⁻¹ᵁ U), x ∈ O ∧ IsStandardSmoothOfRelativeDimension 1 (f.appLE U O e).hom) :
    SmoothOfRelativeDimension 1 (f ∣_ V) := by
  choose U hU O hO e h_x_ne_zero hQ using fun x : (f ⁻¹ᵁ V).toScheme => H x.1 x.2
  have hP : ∀ x, SmoothOfRelativeDimension 1 ((O x).ι ≫ f) := fun x => by
    have := standard_smooth_implies_smooth_relative_dim_one f (U x) (O x) (hU x) (hO x) (e x) (hQ x)
    rw [← Scheme.Hom.resLE_comp_ι f (e x)]
    exact (inferInstance : SmoothOfRelativeDimension (1 + 0) (f.resLE (U x) (O x) (e x) ≫ (U x).ι))
  let g := fun x => (O x).ι ∣_ (f ⁻¹ᵁ V)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1)
    (fun x => (g x).opensRange) ?_ fun x => ?_
  · rw [eq_top_iff]
    rintro x -
    simp only [TopologicalSpace.Opens.mem_iSup]
    refine ⟨x, ⟨⟨x.1, h_x_ne_zero x⟩, x.2⟩, ?_⟩
    apply Subtype.ext
    exact (morphismRestrict_base_coe (O x).ι (f ⁻¹ᵁ V) ⟨⟨x.1, h_x_ne_zero x⟩, x.2⟩).trans rfl
  · rw [← IsOpenImmersion.isoOfRangeEq_inv_fac (g x) (g x).opensRange.ι (by simp),
      Category.assoc]
    refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
    have := IsZariskiLocalAtTarget.restrict (P := @SmoothOfRelativeDimension 1) (hP x) V
    rwa [morphismRestrict_comp] at this


theorem pointwise_standard_smooth_existence (hS : local_smoothness_from_nonzero_derivation) (hC : open_set_characterization) (Φ : geometric_setup_field_extension_valuation)
    (z : Φ.X) (hz : Φ.slope_condition z) :
    ∃ (U : Φ.T.Opens) (_ : IsAffineOpen U) (O : Φ.X.Opens) (_ : IsAffineOpen O)
      (e : O ≤ Φ.π ⁻¹ᵁ U), z ∈ O ∧
        IsStandardSmoothOfRelativeDimension 1 (Φ.π.appLE U O e).hom := by
  obtain ⟨χ, h_witness_36⟩ := Φ.elim_2 z
  obtain ⟨a, ha⟩ := ((hC Φ).2.2 χ z h_witness_36).mp hz
  have hmem : ∀ b : Γ(Φ.X, χ.U), z ∈ Φ.X.basicOpen b ↔
      b ∉ (χ.affine.primeIdealOf ⟨z, h_witness_36⟩).asIdeal := fun b => by
    have e1 := SetLike.ext_iff.mp (χ.affine.fromSpec_preimage_basicOpen b)
      (χ.affine.primeIdealOf ⟨z, h_witness_36⟩)
    have e2 : χ.affine.fromSpec (χ.affine.primeIdealOf ⟨z, h_witness_36⟩) ∈ Φ.X.basicOpen b ↔
        χ.affine.primeIdealOf ⟨z, h_witness_36⟩ ∈ PrimeSpectrum.basicOpen b := e1
    rw [χ.affine.fromSpec_primeIdealOf] at e2
    exact e2.trans (PrimeSpectrum.mem_basicOpen _ _)
  obtain ⟨r, hr, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hS χ.A χ.B χ.δ χ.derivation_is_jacobian_2 _
    (χ.affine.primeIdealOf ⟨z, h_witness_36⟩).isPrime ⟨a, (hmem _).mp ha⟩
  refine ⟨χ.V, χ.is_affine_open_3, _, χ.affine.basicOpen r, (Φ.X.basicOpen_le r).trans χ.le,
    (hmem r).mpr hr, ?_⟩
  let _ : Algebra χ.B Γ(Φ.X, Φ.X.basicOpen r) :=
    (Φ.X.presheaf.map (homOfLE (Φ.X.basicOpen_le r)).op).hom.toAlgebra
  have : IsLocalization.Away r Γ(Φ.X, Φ.X.basicOpen r) := χ.affine.isLocalization_basicOpen r
  have key := standard_smooth_composition_localization (A := χ.A) (C := Γ(Φ.X, Φ.X.basicOpen r)) r aeval_homogeneous_scaling_span_integrality_transcendence
  have heq : (Φ.π.appLE χ.V (Φ.X.basicOpen r) ((Φ.X.basicOpen_le r).trans χ.le)).hom =
      (algebraMap χ.B Γ(Φ.X, Φ.X.basicOpen r)).comp (algebraMap χ.A χ.B) := by
    rw [← Scheme.Hom.appLE_map _ χ.le (homOfLE (Φ.X.basicOpen_le r)).op]
    rfl
  rw [heq]
  exact key

end section_name_5

theorem main_smoothness_conclusion : implication_chain_four_hypotheses_smoothness := by
  intro _ hS hC Φ V hV
  refine local_standard_smooth_implies_smooth_restriction Φ.π V fun x hx => ?_
  exact pointwise_standard_smooth_existence hS hC Φ x (hV _ hx x rfl)

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
