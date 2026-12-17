import Mathlib
import Background.scheme_structure_morphism
import Background.derivation_ideal_closure
import Background.derivation_localization_ideal
import Background.colon_ideal_sheaf

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem ring_iso_hom_bijective {A B : CommRingCat.{u}} (i : A ≅ B) :
    Function.Bijective i.hom.hom :=
  ConcreteCategory.bijective_of_isIso i.hom

private theorem inverse_ring_equiv_ideal_map_comap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (ψ : B →+* A) (h1 : ∀ a, ψ (φ a) = a) (h2 : ∀ b, φ (ψ b) = b) (J : Ideal A) :
    Ideal.map φ J = Ideal.comap ψ J := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, h1]
    exact ha
  · intro x hx
    rw [Ideal.mem_comap] at hx
    have hmem := Ideal.mem_map_of_mem φ hx
    rwa [h2 x] at hmem

private theorem comap_ideal_sheaf_open_immersion {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (V : X.affineOpens) (hU : IsAffineOpen (f ''ᵁ (V : X.Opens)))
    (e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens))) :
    (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f V]
  have happ : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e = (f.appIso (V : X.Opens)).hom :=
    (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  rw [happ]
  have h1 : ∀ a, (f.appIso (V : X.Opens)).inv.hom ((f.appIso (V : X.Opens)).hom.hom a) = a :=
    fun a => CommRingCat.inv_hom_apply (f.appIso (V : X.Opens)) a
  have h2 : ∀ b, (f.appIso (V : X.Opens)).hom.hom ((f.appIso (V : X.Opens)).inv.hom b) = b :=
    fun b => CommRingCat.hom_inv_apply (f.appIso (V : X.Opens)) b
  exact (inverse_ring_equiv_ideal_map_comap _ _ h1 h2 _).symm

private theorem open_immersion_appLE_bijective_ideal_sheaf_smooth_resolution_2 {Z W : Scheme.{u}} (f : W ⟶ Z) [IsOpenImmersion f]
    (V : W.Opens) (e : V ≤ f ⁻¹ᵁ (f ''ᵁ V)) :
    Function.Bijective (f.appLE (f ''ᵁ V) V e).hom := by
  have h : f.appLE (f ''ᵁ V) V e = (f.appIso V).hom := (Scheme.Hom.appIso_hom' f V).symm
  rw [h]
  exact ring_iso_hom_bijective (f.appIso V)

private theorem appLE_compatible_with_spec_map (K : Type u) [CommRing K] {Z W : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of K)) (f : W ⟶ Z) (U : Z.Opens) (V : W.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (a : K) :
    (f.appLE U V e).hom (structure_morphism_ring_hom K q U a) = structure_morphism_ring_hom K (f ≫ q) V a := by
  have key : (f.appLE U V e).hom.comp (structure_morphism_ring_hom K q U)
      = structure_morphism_ring_hom K (f ≫ q) V := by
    rw [structure_morphism_ring_hom_unfold, structure_morphism_ring_hom_unfold, ← CommRingCat.hom_comp, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact DFunLike.congr_fun key a

private theorem ideal_construction_commutes_with_ring_equiv (K : Type u) [CommRing K]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (φ : S →+* S') (hφ : Function.Bijective φ)
    (hcomp : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    [Module.FinitePresentation S Ω[S⁄K]]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (colon_iterate K P r J) =
      colon_iterate K (Ideal.map φ P) r (Ideal.map φ J) := by
  let _ : Algebra S S' := φ.toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
  have : IsLocalization.Away (1 : S) S' :=
    IsLocalization.away_of_isUnit_of_bijective (hr := isUnit_one) (H := hφ)
  exact iterated_jacobic_product_commutes_away_localization K (1 : S) hP r J

private theorem ideal_construction_commutes_scheme_morphism (K : Type u) [CommRing K] [IsNoetherianRing K]
    {Z W : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : W ⟶ Z) [LocallyOfFiniteType (f ≫ q)]
    (U : Z.affineOpens) (V : W.affineOpens) (e : (V : W.Opens) ≤ f ⁻¹ᵁ (U : Z.Opens))
    (hbij : Function.Bijective (f.appLE (U : Z.Opens) (V : W.Opens) e).hom)
    (P A : Ideal Γ(Z, (U : Z.Opens))) (r : ℕ) :
    Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
        (@colon_iterate K _ _ _ (structure_morphism_algebra K q (U : Z.Opens)) P r A) =
      @colon_iterate K _ _ _ (structure_morphism_algebra K (f ≫ q) (V : W.Opens))
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom P) r
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom A) := by
  have hfp := @kaehler_finite_presentation K _ _ Z q _ U
    (structure_morphism_algebra K q (U : Z.Opens)) (algebra_map_eq_structure_morphism K q (U : Z.Opens))
  have hno := @noetherian_affine_section K _ _ Z q _ U
    (structure_morphism_algebra K q (U : Z.Opens)) (algebra_map_eq_structure_morphism K q (U : Z.Opens))
  have hP : P.FG := IsNoetherian.noetherian P
  have hcomp : ∀ a : K, (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
      (@algebraMap K Γ(Z, (U : Z.Opens)) _ _ (structure_morphism_algebra K q (U : Z.Opens)) a) =
      @algebraMap K Γ(W, (V : W.Opens)) _ _ (structure_morphism_algebra K (f ≫ q) (V : W.Opens)) a := by
    intro a
    rw [algebra_map_eq_structure_morphism, algebra_map_eq_structure_morphism]
    exact appLE_compatible_with_spec_map K q f (U : Z.Opens) (V : W.Opens) e a
  exact @ideal_construction_commutes_with_ring_equiv K _ Γ(Z, (U : Z.Opens)) Γ(W, (V : W.Opens)) _ _
    (structure_morphism_algebra K q (U : Z.Opens)) (structure_morphism_algebra K (f ≫ q) (V : W.Opens))
    (f.appLE (U : Z.Opens) (V : W.Opens) e).hom hbij hcomp hfp P hP r A

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
  (g : Y ⟶ X) [IsOpenImmersion g] [LocallyOfFiniteType (g ≫ p)]

theorem ideal_sheaf_construction_comap_section
    (P A : X.IdealSheafData) (r : ℕ) (V : Y.affineOpens) :
    ((iterate_colon_ideal_sheaf k p P r A).comap g).ideal V =
      (iterate_colon_ideal_sheaf k (g ≫ p) (P.comap g) r (A.comap g)).ideal V := by
  have hU : IsAffineOpen (g ''ᵁ (V : Y.Opens)) := V.2.image_of_isOpenImmersion g
  have e : (V : Y.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : Y.Opens)) := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hbij : Function.Bijective
      (g.appLE (g ''ᵁ (V : Y.Opens)) (V : Y.Opens) e).hom :=
    open_immersion_appLE_bijective_ideal_sheaf_smooth_resolution_2 g (V : Y.Opens) e
  rw [comap_ideal_sheaf_open_immersion _ g V hU e, iterate_colon_ideal_apply,
    iterate_colon_ideal_apply, comap_ideal_sheaf_open_immersion P g V hU e,
    comap_ideal_sheaf_open_immersion A g V hU e]
  exact ideal_construction_commutes_scheme_morphism k p g ⟨g ''ᵁ (V : Y.Opens), hU⟩ V e hbij _ _ r

theorem ideal_sheaf_construction_comap
    (P A : X.IdealSheafData) (r : ℕ) :
    (iterate_colon_ideal_sheaf k p P r A).comap g =
      iterate_colon_ideal_sheaf k (g ≫ p) (P.comap g) r (A.comap g) :=
  Scheme.IdealSheafData.ext
    (funext fun V => ideal_sheaf_construction_comap_section k p g P A r V)

end ideal_sheaf_smooth_resolution
