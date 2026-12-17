import Proofs.affine_chart_covering
import Proofs.scheme_resolution_property

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem spec_map_specializes_to_prime (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (closed_point_of_field K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem spec_map_is_generic_point (A : Subalgebra k K) :
    specializes_from_closed_point (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => spec_map_specializes_to_prime A q

theorem stalk_specialization_injective_on_integral_scheme {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem generic_point_dense_closure {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : specializes_from_closed_point η) : closure {η.base (closed_point_of_field K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem localization_at_prime_fixes_K (y : K) :
    localization_at_closed_point_to_field (algebraMap K (Localization.AtPrime (closed_point_of_field K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem stalk_iso_compat_with_spec_map (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    localization_at_prime_to_field A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      stalk_to_field_map (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (spec_map_is_generic_point A) q s := by
  suffices H : localization_at_prime_to_field A q = (stalk_to_field_map (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (spec_map_is_generic_point A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, localization_lift_respects_algebra_map, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (spec_map_is_generic_point A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (closed_point_of_field K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (spec_map_is_generic_point A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (closed_point_of_field K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (closed_point_of_field K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (closed_point_of_field K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (closed_point_of_field K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (closed_point_of_field K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = localization_at_closed_point_to_field ((Spec.stalkIso (CommRingCat.of K) (closed_point_of_field K)).hom.hom
    (((Spec.map φ).stalkMap (closed_point_of_field K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (spec_map_is_generic_point A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (localization_at_prime_fixes_K _).symm

theorem fiber_family_implies_generic_point {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X}
    (hι : affine_chart_covering_condition Y f η ι) : specializes_from_closed_point η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (spec_map_specializes_to_prime (Y.local_deriv_bound b) q)

theorem fiber_family_implies_integral {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X} (hι : affine_chart_covering_condition Y f η ι) : IsIntegral X := by
  have hgen := fiber_family_implies_generic_point hι
  obtain ⟨-, -, h_main_bound_4, -⟩ := finite_type_pullback_property.locally_finite_type_quasi_compact_reduced (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← generic_point_dense_closure hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem generic_point_stalk_map_injective {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : specializes_from_closed_point η) (x : X) : Function.Injective (stalk_to_field_map η hη x) := by
  have subfield_membership : IsField (X.presheaf.stalk (η.base (closed_point_of_field K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [generic_point_dense_closure hη, irreducibleComponents_eq_singleton])
  let _ := subfield_membership.toField
  have h1 : Function.Injective
      (localization_at_closed_point_to_field.comp (η.stalkMap (closed_point_of_field K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (stalk_specialization_injective_on_integral_scheme (hη x))

theorem generic_point_stalk_map_natural {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : specializes_from_closed_point η) (eta_bound : specializes_from_closed_point η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    stalk_to_field_map η' eta_bound x' ((π.stalkMap x').hom r) = stalk_to_field_map η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (closed_point_of_field K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (eta_bound x') ≫ η'.stalkMap (closed_point_of_field K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (closed_point_of_field K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (eta_bound x'))).trans (Category.assoc _ _ _)
  change localization_at_closed_point_to_field ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (eta_bound x') ≫
      η'.stalkMap (closed_point_of_field K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    localization_at_closed_point_to_field ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (closed_point_of_field K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem fiber_family_stalk_ring_iso {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X}
    (hι : affine_chart_covering_condition Y f η ι) (hη : specializes_from_closed_point η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.local_deriv_bound b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, localization_at_prime_to_field (Y.local_deriv_bound b) q (e r) = stalk_to_field_map η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.local_deriv_bound b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← generic_point_stalk_map_natural (ι b) hη (spec_map_is_generic_point (Y.local_deriv_bound b)) (hb b).2.2 q r]
  exact stalk_iso_compat_with_spec_map (Y.local_deriv_bound b) q _

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness
