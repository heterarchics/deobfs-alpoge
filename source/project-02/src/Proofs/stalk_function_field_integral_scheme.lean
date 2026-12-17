import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace stalk_function_field_integral_scheme
open CategoryTheory AlgebraicGeometry

lemma integral_scheme_generic_point (Y : Scheme.{0}) [IsIntegral Y] : derivative_region (generic_point_to_integral_scheme Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

lemma stalk_function_field_unit_iff {X : Scheme.{0}} [IsIntegral X] (y : X) (a : X.presheaf.stalk y) :
    regular_and_invertible y (algebraMap _ X.functionField a) ↔ IsUnit a := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk y) X.functionField
  constructor
  · rintro ⟨h0, -, hb⟩
    obtain ⟨b, hb⟩ := RingHom.mem_range.mp hb
    refine isUnit_iff_exists_inv'.mpr ⟨b, hinj ?_⟩
    rw [map_mul, hb, map_one, inv_mul_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    have h1 : algebraMap _ X.functionField (↑u⁻¹ : X.presheaf.stalk y) *
        algebraMap _ X.functionField (u : X.presheaf.stalk y) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    refine ⟨right_ne_zero_of_mul_eq_one h1,
      RingHom.mem_range.mpr ⟨_, rfl⟩,
      RingHom.mem_range.mpr ⟨(↑u⁻¹ : X.presheaf.stalk y), ?_⟩⟩
    exact eq_inv_of_mul_eq_one_left h1

lemma stalk_specialization_function_field_compat_stalk_function_field_integral_scheme {Y X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (i : Y ⟶ X)
    (p : Spec (.of L) ⟶ Y) (z : Y) (h : derivative_region p ⤳ z) (a : X.presheaf.stalk (i z)) :
    stalk_eval_at_point (p ≫ i) (algebraMap _ X.functionField a)
      (Scheme.stalkClosedPointTo p (Y.presheaf.stalkSpecializes h (i.stalkMap z a))) := by
  refine ⟨X.presheaf.stalkSpecializes (i.base.hom.map_specializes h) a, ?_, ?_⟩
  · simp only [RingHom.algebraMap_toAlgebra]
    exact DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp X.presheaf _ _)) a
  · rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (Scheme.stalkClosedPointTo p).hom
      (Scheme.Hom.stalkSpecializes_stalkMap_apply i _ z h a)

lemma stalk_closed_point_to_function_field {Y : Scheme.{0}} [IsIntegral Y] (z : Y) (h : derivative_region (generic_point_to_integral_scheme Y) ⤳ z)
    (b : Y.presheaf.stalk z) :
    Scheme.stalkClosedPointTo (generic_point_to_integral_scheme Y) (Y.presheaf.stalkSpecializes h b) =
      algebraMap _ Y.functionField b := by
  simp only [generic_point_to_integral_scheme, Scheme.stalkClosedPointTo_fromSpecStalk,
    TopCat.Presheaf.stalkCongr_hom, RingHom.algebraMap_toAlgebra]
  exact DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp (TopCat.Presheaf.stalkSpecializes_comp Y.presheaf _ _)) b

end stalk_function_field_integral_scheme

theorem stalk_function_field_integral_scheme : nonarchimedean_place_extension_prop := by
  intro _ _ _ Y X _ _ i
  have hη : derivative_region (generic_point_to_integral_scheme Y) = genericPoint Y := stalk_function_field_integral_scheme.integral_scheme_generic_point Y
  refine ⟨?_, ?_⟩
  · show i (derivative_region (generic_point_to_integral_scheme Y)) = _
    rw [hη]
  · intro z f hf
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp hf
    have hz : derivative_region (generic_point_to_integral_scheme Y) ⤳ z := hη ▸ (genericPoint_spec Y).specializes trivial
    refine ⟨algebraMap _ Y.functionField (i.stalkMap z a), ?_, RingHom.mem_range.mpr ⟨_, rfl⟩,
      ?_, ?_⟩
    · have := stalk_function_field_integral_scheme.stalk_specialization_function_field_compat_stalk_function_field_integral_scheme i (generic_point_to_integral_scheme Y) z hz a
      rwa [stalk_function_field_integral_scheme.stalk_closed_point_to_function_field] at this
    · rw [stalk_function_field_integral_scheme.stalk_function_field_unit_iff, stalk_function_field_integral_scheme.stalk_function_field_unit_iff]
      exact isUnit_map_iff (i.stalkMap z).hom a
    · intro L _ p c hp
      subst hp
      constructor
      · rintro ⟨a', ha', rfl⟩
        have := IsFractionRing.injective (X.presheaf.stalk (i (derivative_region p))) X.functionField ha'
        subst this
        refine ⟨i.stalkMap _ a', rfl, ?_⟩
        rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]
        rfl
      · rintro ⟨b', hb', rfl⟩
        have := IsFractionRing.injective (Y.presheaf.stalk (derivative_region p)) Y.functionField hb'
        subst this
        exact ⟨a, rfl, by rw [AlgebraicGeometry.Scheme.stalkClosedPointTo_comp]; rfl⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
