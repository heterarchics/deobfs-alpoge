import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_spec
import Background.ideal_sheaf_lifting
import Background.rees_algebra_graded
import Background.toric_affine_patch_morphism
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u

def lift_finset_to_ulift (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem mem_lift_finset_to_ulift {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ lift_finset_to_ulift.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem mem_lift_finset_up_iff {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ lift_finset_to_ulift.{u} m S ↔ j ∈ S :=
  mem_lift_finset_to_ulift S _

theorem mem_lift_finset_up_of_mem {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ lift_finset_to_ulift.{u} m S :=
  (mem_lift_finset_to_ulift S _).mpr hj

theorem down_mem_of_mem_lift_finset {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ lift_finset_to_ulift.{u} m S) : x.down ∈ S :=
  (mem_lift_finset_to_ulift S x).mp hx

abbrev vanishing_ideal_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  pullback_ideal k (lift_finset_to_ulift.{u} m S)

def affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 (k : Type u) [Field k] (m : ℕ) :
    affine_space_scheme k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem app_top_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem spec_map_app_top_hom {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem coord_to_X_under_spec_iso (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem X_to_coord_under_spec_iso (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← coord_to_X_under_spec_iso k m j, ← app_top_comp_eq, Iso.hom_inv_id]
  simp

private theorem spec_iso_inv_comp_constant_map (k : Type u) [Field k] (m : ℕ) :
    (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv ≫ affine_space_structure_morphism k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [affine_space_spec_iso_ideal_sheaf_smooth_resolution_2, affine_space_structure_morphism]

abbrev vanishing_scheme (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  proj_scheme_of_ideal (vanishing_ideal_ideal_sheaf_smooth_resolution k m S)

def vanishing_scheme_to_affine_space (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    vanishing_scheme k m S ⟶ affine_space_scheme k m :=
  blowup_to_spec_2.blowup_to_spec (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) ≫ (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv

private theorem comap_vanishing_ideal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (ideal_sheaf_data_of_ideal (vanishing_ideal_ideal_sheaf_smooth_resolution k m S)).comap (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).hom
      = coordinate_ideal_sheaf_data k m S := by
  have : IsAffine (affine_space_scheme k m) := inferInstance
  have h_set_eq_singleton : ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(lift_finset_to_ulift.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (down_mem_of_mem_lift_finset (Finset.mem_coe.mp hj)),
        (X_to_coord_under_spec_iso k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (mem_lift_finset_up_of_mem (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact X_to_coord_under_spec_iso k m (ULift.up i)
  have hI : (vanishing_ideal_ideal_sheaf_smooth_resolution k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(lift_finset_to_ulift.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    variable_ideal_eq_span k (lift_finset_to_ulift.{u} m S)
  rw [ideal_sheaf_data_of_ideal_unfold, Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, hI,
    Ideal.map_span, Ideal.map_span, h_set_eq_singleton]

theorem vanishing_scheme_closed_immersion (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    normalized_blowup (vanishing_scheme_to_affine_space k m S) (coordinate_ideal_sheaf_data k m S) := by
  rw [← comap_vanishing_ideal k m S]
  exact (closed_immersion_is_closed_embedding (vanishing_ideal_ideal_sheaf_smooth_resolution k m S)).lifting_property_iso_invariance
    (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).symm

abbrev away_index_element (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(vanishing_ideal_ideal_sheaf_smooth_resolution k m S) :=
  subalgebra_X_element k (lift_finset_to_ulift.{u} m S) (ULift.up s) (mem_lift_finset_up_of_mem hs)

abbrev away_ring_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (reesAlgebra_degree_component (vanishing_ideal_ideal_sheaf_smooth_resolution k m S))
    (rees_algebra_of_ideal_elem (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) (away_index_element k m S s hs))

def away_ring_iso_mv_polynomial (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    away_ring_ideal_sheaf_smooth_resolution k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @ring_equiv_away_mvPolynomial k _ (ULift.{u} (Fin m)) (Classical.decEq _) (lift_finset_to_ulift.{u} m S) (ULift.up s)
    (mem_lift_finset_up_of_mem hs)

def away_ring_iso_mv_polynomial_comm_ring_cat (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (away_ring_ideal_sheaf_smooth_resolution k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (away_ring_iso_mv_polynomial k m S s hs).toCommRingCatIso

def away_spec_iso_polynomial_spec (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (away_ring_ideal_sheaf_smooth_resolution k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (away_ring_iso_mv_polynomial_comm_ring_cat k m S s hs).inv
  inv := Spec.map (away_ring_iso_mv_polynomial_comm_ring_cat k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def local_resolution_iso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (away_ring_ideal_sheaf_smooth_resolution k m S s hs)) ≅ affine_space_scheme k m :=
  away_spec_iso_polynomial_spec k m S s hs ≪≫ (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).symm

def away_scheme_map (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (away_ring_ideal_sheaf_smooth_resolution k m S s hs)) ⟶ vanishing_scheme k m S :=
  blowup_away_open_immersion (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) (away_index_element k m S s hs)

instance away_scheme_map_is_open_immersion (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (away_scheme_map k m S s hs) :=
  blowup_away_is_open_immersion (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) (away_index_element k m S s hs)

private def away_ker_algebra_map (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @multiply_by_X_s_aeval k _ (ULift.{u} (Fin m)) (Classical.decEq _) (lift_finset_to_ulift.{u} m S) (ULift.up s)

private theorem away_spec_map_commutes (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (away_ker_algebra_map k m S s).toRingHom)
        ≫ (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv
      = (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv ≫ affine_patch_morphism k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (away_ker_algebra_map k m S s).toRingHom)
          ≫ (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv) ≫ affine_space_structure_morphism k m
      = ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv ≫ affine_patch_morphism k m S s) ≫ affine_space_structure_morphism k m
    rw [Category.assoc, Category.assoc, tor_mult_is_iso, spec_iso_inv_comp_constant_map,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [away_ker_algebra_map]
  · intro i
    show (Spec.map (CommRingCat.ofHom (away_ker_algebra_map k m S s).toRingHom)
          ≫ (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv ≫ affine_patch_morphism k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [app_top_comp_eq, app_top_comp_eq, coord_to_X_under_spec_iso,
      spec_map_app_top_hom, tor_mult_coord_action]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, coord_to_X_under_spec_iso, coord_to_X_under_spec_iso]
      simp [away_ker_algebra_map, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, coord_to_X_under_spec_iso]
      simp [away_ker_algebra_map, ULift.ext_iff, hc]

theorem away_map_factors_through_iso (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    away_scheme_map k m S s hs ≫ vanishing_scheme_to_affine_space k m S =
      (local_resolution_iso k m S s hs).hom ≫ affine_patch_morphism k m S s := by
  have hcomp : (away_ring_iso_mv_polynomial k m S s hs).symm.toRingHom.comp
      (away_ker_algebra_map k m S s).toRingHom
      = away_localization_ring_hom (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) (away_index_element k m S s hs) :=
    @multivariate_poly_ring_hom_comp_eq k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (lift_finset_to_ulift.{u} m S) (ULift.up s) (mem_lift_finset_up_of_mem hs)
  have mv_poly_bounded : CommRingCat.ofHom (away_localization_ring_hom (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) (away_index_element k m S s hs))
      = CommRingCat.ofHom (away_ker_algebra_map k m S s).toRingHom ≫
        CommRingCat.ofHom (away_ring_iso_mv_polynomial k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show blowup_away_open_immersion (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) (away_index_element k m S s hs) ≫
      (blowup_to_spec_2.blowup_to_spec (vanishing_ideal_ideal_sheaf_smooth_resolution k m S) ≫ (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).inv)
    = (local_resolution_iso k m S s hs).hom ≫ affine_patch_morphism k m S s
  rw [← Category.assoc, spec_map_compatibility_ideal_sheaf_smooth_resolution, algebraMap_eq_away_localization_hom, mv_poly_bounded,
    Spec.map_comp, Category.assoc, away_spec_map_commutes k m S s, ← Category.assoc]
  rfl

theorem away_opens_cover (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (away_scheme_map k m S i.1 i.2))
      = (⊤ : (vanishing_scheme k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← affine_cover_by_D_X k (lift_finset_to_ulift.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, down_mem_of_mem_lift_finset j.2⟩ ?_
  exact le_rfl

end ideal_sheaf_smooth_resolution

end
