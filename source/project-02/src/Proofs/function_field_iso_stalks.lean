import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace function_field_iso_open_immersion_2
open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] [IsIntegral X] [IsIntegral Y]

def function_field_iso_open_immersion : Y.functionField ≅ X.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isOpenImmersion f))).symm ≪≫
    asIso (f.stalkMap (genericPoint X))

theorem stalk_specializes_commutes (y : X) :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial) ≫ (function_field_iso_open_immersion f).hom =
      f.stalkMap y ≫ X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
  rw [← Scheme.Hom.stalkSpecializes_stalkMap]
  simp only [function_field_iso_open_immersion, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  exact TopCat.Presheaf.stalkSpecializes_comp_assoc ..

theorem algebra_map_compat_function_field_iso (y : X) (s : Y.presheaf.stalk (f y)) :
    (function_field_iso_open_immersion f).hom (algebraMap (Y.presheaf.stalk (f y)) Y.functionField s) =
      algebraMap (X.presheaf.stalk y) X.functionField (f.stalkMap y s) :=
  DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (stalk_specializes_commutes f y)) s

theorem germ_top_commutes_function_field_iso :
    Y.presheaf.germ ⊤ (genericPoint Y) trivial ≫ (function_field_iso_open_immersion f).hom =
      f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial := by
  simp only [function_field_iso_open_immersion, Iso.trans_hom, Iso.symm_hom, TopCat.Presheaf.stalkCongr_inv, asIso_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
  rfl

end function_field_iso_open_immersion_2

theorem function_field_iso_open_immersion_2 : prop_implication_o_field_extension_valuation := by
  intro hb F _ C O _ 𝒳 t i hs hp
  obtain ⟨hi, hX, -⟩ := hb.dvr_faltings F C O 𝒳 t i hs hp
  have := hX
  have := hi
  refine ⟨hX, (function_field_iso_open_immersion_2.function_field_iso_open_immersion i).commRingCatIsoToRingEquiv, ?_, ?_⟩
  · intro a
    have h1 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (function_field_iso_open_immersion_2.germ_top_commutes_function_field_iso i))
      (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a))
    have e1 := DFunLike.congr_fun
      (CommRingCat.hom_ext_iff.mp (congrArg AlgebraicGeometry.Scheme.Hom.appTop hp.w))
      ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)
    have e2 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom O.subtype))) a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at h1 e1 e2
    have h2 : i.appTop (t.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of O)).inv a)) =
        C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv (a : F)) := by
      exact e1.trans
        (congrArg (fun z => (AlgebraicGeometry.Scheme.Hom.appTop C.hom).hom z) e2.symm)
    show (function_field_iso_open_immersion_2.function_field_iso_open_immersion i).hom (section_ring_hom t a) = section_ring_hom C.hom (a : F)
    simp only [section_ring_hom, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [h1, h2]
  · intro y
    ext g
    simp only [stalk_image_subring, Set.mem_image, SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨i.stalkMap y s, (function_field_iso_open_immersion_2.algebra_map_compat_function_field_iso i y s).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨s', rfl⟩ :=
        (CategoryTheory.asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective s
      exact ⟨_, ⟨s', rfl⟩, function_field_iso_open_immersion_2.algebra_map_compat_function_field_iso i y s'⟩

end bounded_height_framework.smooth_proper_integral_curve
