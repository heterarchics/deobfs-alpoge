import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace evaluation_at_maximal_ideal

open CategoryTheory AlgebraicGeometry

variable {X : Scheme.{0}} [IsIntegral X]

theorem inj (x : X) : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

theorem is_unit_subring_iff (x : X) (a : X.presheaf.stalk x) :
    IsUnit a ↔ regular_and_invertible x (algebraMap (X.presheaf.stalk x) X.functionField a) := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := ha.exists_right_inv
    have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField b = 1 := by
      rw [← map_mul, hb, map_one]
    refine ⟨left_ne_zero_of_mul_eq_one h1, ⟨a, rfl⟩, ⟨b, ?_⟩⟩
    exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
  · rintro ⟨kernel_nonzero, -, ⟨b, hb⟩⟩
    refine IsUnit.of_mul_eq_one b (inj x ?_)
    rw [map_mul, map_one, hb, mul_inv_cancel₀ kernel_nonzero]

noncomputable def lift_equiv_unique (x : X) : X.presheaf.stalk x ≃+* stalk_image_subring x :=
  RingEquiv.ofBijective (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun _ _ h => inj x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

theorem stalk_equiv_coerces_to_algebra_map (x : X) (a : X.presheaf.stalk x) :
    (lift_equiv_unique x a : X.functionField) = algebraMap (X.presheaf.stalk x) X.functionField a := rfl

theorem field_to_complex_is_local_hom {K K' : Type} [Field K] [Field K'] (σ : K →+* K') : IsLocalHom σ :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem stalk_to_function_field_germ_compat (U : X.Opens) (h : genericPoint X ∈ U) (x : X) (hx : x ∈ U)
    (a : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx _ a

omit [IsIntegral X] in
theorem germ_stalk_closed_point_coherence {L : Type} [Field L] (q₁ q₂ : Spec (.of L) ⟶ X) (e : q₁ = q₂) (U : X.Opens)
    (h₁ : derivative_region q₁ ∈ U) (h₂ : derivative_region q₂ ∈ U) :
    X.presheaf.germ U _ h₁ ≫ Scheme.stalkClosedPointTo q₁ =
      X.presheaf.germ U _ h₂ ≫ Scheme.stalkClosedPointTo q₂ := by
  subst e; rfl

theorem specialization_characterization {L : Type} [Field L] (q : Spec (.of L) ⟶ X) (x : X)
    (ψ : X.presheaf.stalk x ⟶ CommRingCat.of L) (hx : derivative_region q = x)
    (hψ : ∀ (U : X.Opens) (hU : derivative_region q ∈ U),
      X.presheaf.germ U _ hU ≫ Scheme.stalkClosedPointTo q = X.presheaf.germ U x (hx ▸ hU) ≫ ψ)
    (f : X.functionField) (z : L) :
    stalk_eval_at_point q f z ↔ ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = f ∧ ψ a = z := by
  subst hx
  have : Scheme.stalkClosedPointTo q = ψ :=
    TopCat.Presheaf.stalk_hom_ext _ fun U hU => hψ U hU
  simp only [stalk_eval_at_point, this]

theorem h_vanishes_on_U : evaluation_at_maximal_ideal := by
  intro X _ L _ p
  have complex_sign_to_zmod2 : ∀ f z, stalk_eval_at_point p f z ↔ ∃ a : X.presheaf.stalk (derivative_region p),
      algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · let e := lift_equiv_unique (derivative_region p)
    refine ⟨(Scheme.stalkClosedPointTo p).hom.comp e.symm.toRingHom, ?_, ?_⟩
    · intro f z
      rw [complex_sign_to_zmod2]
      constructor
      · rintro ⟨a, rfl, rfl⟩
        refine ⟨⟨a, rfl⟩, ?_⟩
        have : (⟨_, ⟨a, rfl⟩⟩ : stalk_image_subring (derivative_region p)) = e a := rfl
        simp [this]
      · rintro ⟨h, rfl⟩
        refine ⟨e.symm ⟨f, h⟩, ?_, rfl⟩
        rw [← stalk_equiv_coerces_to_algebra_map, RingEquiv.apply_symm_apply]
    · intro f
      have hf : f.1 = algebraMap _ X.functionField (e.symm f) := by
        rw [← stalk_equiv_coerces_to_algebra_map, RingEquiv.apply_symm_apply]
      rw [hf, ← is_unit_subring_iff, RingHom.comp_apply, ← isUnit_iff_ne_zero]
      exact isUnit_map_iff _ _
  · intro U h a z hx
    rw [complex_sign_to_zmod2]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨hx, congrArg _ (inj _ ?_)⟩
      rw [hb, stalk_to_function_field_germ_compat U h _ hx]
    · rintro ⟨hx', rfl⟩
      exact ⟨_, stalk_to_function_field_germ_compat U h _ hx' a, rfl⟩
  · intro L' _ σ
    have : IsLocalHom σ := field_to_complex_is_local_hom σ
    have : IsLocalHom (CommRingCat.ofHom σ).hom := field_to_complex_is_local_hom σ
    have existence_special_eigenvector : derivative_region (spec σ ≫ p) = derivative_region p :=
      (Scheme.Hom.comp_apply (spec σ) p _).trans (congrArg p Spec_closedPoint)
    refine ⟨existence_special_eigenvector, fun f z' => ?_⟩
    have : IsLocalHom (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ).hom :=
      CommRingCat.isLocalHom_comp _ _
    have heq : spec σ ≫ p =
        Spec.map (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) ≫
          X.fromSpecStalk (derivative_region p) := by
      rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    rw [specialization_characterization (spec σ ≫ p) (derivative_region p)
      (Scheme.stalkClosedPointTo p ≫ CommRingCat.ofHom σ) existence_special_eigenvector
      (fun U hU => (germ_stalk_closed_point_coherence _ _ heq U hU (heq ▸ hU)).trans
        (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk _ U _))]
    simp only [complex_sign_to_zmod2]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl, rfl⟩, rfl⟩
      exact ⟨a, rfl, rfl⟩

end evaluation_at_maximal_ideal


theorem main_result_cone_prop_implication : cone_lift_preserves_embedding := by
  exact fun _ _ => evaluation_at_maximal_ideal.h_vanishes_on_U

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
