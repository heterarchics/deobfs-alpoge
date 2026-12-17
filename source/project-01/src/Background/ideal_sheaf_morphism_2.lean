import Mathlib
import Background.differential_ideal_closure
import Background.scheme_structure_morphism
import Background.colon_ideal_sheaf
import Background.saturation_variety_containment

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem app_composition_commutes {X Y Z : Scheme.{u}} (u : X ⟶ Y) (q : Y ⟶ Z) (U : Z.Opens)
    (a : Γ(Z, U)) : ((u ≫ q).app U).hom a = (u.app (q ⁻¹ᵁ U)).hom ((q.app U).hom a) := by
  have h : (u ≫ q).app U = q.app U ≫ u.app (q ⁻¹ᵁ U) := Scheme.Hom.comp_app u q U
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

private theorem ideal_sheaf_comap_le_of_affine_hom {S X : Scheme.{u}} (ι : S ⟶ X) [IsAffineHom ι]
    (L : X.IdealSheafData) (D : S.IdealSheafData)
    (h : ∀ U : X.affineOpens, Ideal.map (ι.app (U : X.Opens)).hom (L.ideal U)
        ≤ D.ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩) :
    L.comap ι ≤ D := by
  have key : ∀ (U : X.affineOpens), L.ideal U
      ≤ RingHom.ker ((D.subschemeι ≫ ι).app (U : X.Opens)).hom := by
    intro U a ha
    have h1 := h U (Ideal.mem_map_of_mem _ ha)
    have h2 : (Scheme.Hom.ker D.subschemeι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩
        = RingHom.ker (D.subschemeι.app (ι ⁻¹ᵁ (U : X.Opens))).hom := by
      rw [Scheme.Hom.ker_apply]
    rw [Scheme.IdealSheafData.ker_subschemeι] at h2
    rw [h2] at h1
    refine RingHom.mem_ker.mpr ?_
    rw [app_composition_commutes]
    exact RingHom.mem_ker.mp h1
  have hle : L ≤ Scheme.Hom.ker (D.subschemeι ≫ ι) := by
    unfold Scheme.Hom.ker
    exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr key
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
  exact hle

private theorem ideal_power_monotone (k : Type u) [CommRing k] {T : Type u} [CommRing T]
    [Algebra k T] (r : ℕ) {I J : Ideal T} (h : I ≤ J) :
    jacobic_iterate k r I ≤ jacobic_iterate k r J := by
  induction r with
  | zero => exact h
  | succ r ih =>
      rw [jacobic_iterate_succ, jacobic_iterate_succ]
      exact differential_ideal_monotone k ih

private theorem structure_sheaf_map_compat (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) :
    (ι.app U).hom.comp (structure_morphism_ring_hom k p U) = structure_morphism_ring_hom k (ι ≫ p) (ι ⁻¹ᵁ U) := by
  have happ : ι.appLE U (ι ⁻¹ᵁ U) le_rfl = ι.app U := Scheme.Hom.appLE_eq_app ι
  have hc : p.appLE ⊤ U (open_subset_preimage_top k p U) ≫ ι.appLE U (ι ⁻¹ᵁ U) le_rfl
      = (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (open_subset_preimage_top k (ι ≫ p) (ι ⁻¹ᵁ U)) :=
    Scheme.Hom.appLE_comp_appLE ι p ⊤ U (ι ⁻¹ᵁ U) (open_subset_preimage_top k p U) le_rfl
  have centralizer_adjoin_approx : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_subset_preimage_top k p U))
        ≫ ι.app U
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        ≫ (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (open_subset_preimage_top k (ι ≫ p) (ι ⁻¹ᵁ U)) := by
    rw [Category.assoc, ← happ, hc]
  rw [structure_morphism_ring_hom_unfold k p U, structure_morphism_ring_hom_unfold k (ι ≫ p) (ι ⁻¹ᵁ U)]
  exact congrArg CommRingCat.Hom.hom centralizer_adjoin_approx

private theorem structure_sheaf_map_on_element (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) (a : k) :
    (ι.app U).hom (structure_morphism_ring_hom k p U a) = structure_morphism_ring_hom k (ι ≫ p) (ι ⁻¹ᵁ U) a :=
  DFunLike.congr_fun (structure_sheaf_map_compat k p ι U) a

private theorem kernel_ideal_sheaf_map_le_comap
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) (U : X.affineOpens) :
    Ideal.map (ι.app (U : X.Opens)).hom ((iterate_colon_ideal_sheaf k p ι.ker r A).ideal U)
      ≤ (iterated_integral_closure k (ι ≫ p) r (A.comap ι)).ideal
          ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
  have hcomm : ∀ a : k,
      (ι.app (U : X.Opens)).hom
          (@algebraMap k _ _ _ (structure_morphism_algebra k p (U : X.Opens)) a)
        = @algebraMap k _ _ _ (structure_morphism_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) a := by
    intro a
    have e1 : @algebraMap k _ _ _ (structure_morphism_algebra k p (U : X.Opens))
        = structure_morphism_ring_hom k p (U : X.Opens) :=
      algebra_map_eq_structure_morphism k p (U : X.Opens)
    have e2 : @algebraMap k _ _ _ (structure_morphism_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
        = structure_morphism_ring_hom k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)) :=
      algebra_map_eq_structure_morphism k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))
    rw [e1, e2]
    exact structure_sheaf_map_on_element k p ι (U : X.Opens) a
  have h_affine_open_condition : ∀ (V : S.affineOpens) (e : (V : S.Opens) ≤ ι ⁻¹ᵁ (U : X.Opens)),
      Ideal.map (ι.appLE (U : X.Opens) (V : S.Opens) e).hom (A.ideal U)
        ≤ (A.comap ι).ideal V := by
    intro V e
    apply Scheme.IdealSheafData.ideal_map_restrict_le_comap_ideal
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Ideal.map (ι.app (U : X.Opens)).hom (A.ideal U)
      ≤ (A.comap ι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact h_affine_open_condition ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ le_rfl
  have halg := @saturation_r_map_le_variety_r_ker k _ _ _ _ _
      (structure_morphism_algebra k p (U : X.Opens))
      (structure_morphism_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
      (@AlgHom.mk k _ _ _ _ _ (structure_morphism_algebra k p (U : X.Opens))
        (structure_morphism_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) (ι.app (U : X.Opens)).hom hcomm)
      (Scheme.Hom.app_surjective ι (U : X.Opens) U.2) _ rfl r (A.ideal U)
  rw [iterate_colon_ideal_apply, Scheme.Hom.ker_apply, iterated_integral_closure_ideal_apply]
  refine le_trans halg ?_
  exact @ideal_power_monotone k _ _ _ (structure_morphism_algebra k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) r _ _
    map_commutes_homogeneous_component_linear_forms_and_integrality_conditions

private theorem kernel_ideal_sheaf_comap_le
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (iterate_colon_ideal_sheaf k p ι.ker r A).comap ι
      ≤ iterated_integral_closure k (ι ≫ p) r (A.comap ι) :=
  ideal_sheaf_comap_le_of_affine_hom ι (iterate_colon_ideal_sheaf k p ι.ker r A)
    (iterated_integral_closure k (ι ≫ p) r (A.comap ι))
    (kernel_ideal_sheaf_map_le_comap k p ι A r)

theorem kernel_ideal_sheaf_comap_le_public
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (iterate_colon_ideal_sheaf k p ι.ker r A).comap ι
      ≤ iterated_integral_closure k (ι ≫ p) r (A.comap ι) :=
  kernel_ideal_sheaf_comap_le k p ι A r

theorem singular_locus_comap_le
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) :
    (colon_ideal_sheaf k p ι.ker A).comap ι ≤ ideal_sheaf_integral_closure k (ι ≫ p) (A.comap ι) := by
  have h := kernel_ideal_sheaf_comap_le_public k p ι A 1
  rwa [iterate_colon_one, iterated_integral_closure_one] at h

end ideal_sheaf_smooth_resolution
