import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry derivation_interpolation_data geometric_setup_field_extension_valuation

theorem sub_namespace_modular_form_theorem : prop_full_chain_to_conclusion := by
  intro _ L Ω _ _ ψ
  refine ⟨Flat.epi_of_flat_of_surjective _, fun X _ q h => ?_⟩
  let e := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h => ψ.injective (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let φ := (Scheme.stalkClosedPointTo q).hom.codRestrict ψ.range fun a => h ⟨_, a, rfl, rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom (e.symm.toRingHom.comp φ)) ≫ X.fromSpecStalk _, ?_⟩
  refine .trans ?_ (Scheme.Spec_stalkClosedPointTo_fromSpecStalk q)
  rw [← Spec.map_comp_assoc]
  congr 2
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply (φ a))

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
