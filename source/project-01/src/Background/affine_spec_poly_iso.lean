import Mathlib
import Background.affine_space_coordinates

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 (k : Type u) [Field k] (v : Type u) :
    affine_space k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def poly_to_global_sections (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(affine_space k v, ⊤) :=
  ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def global_sections_to_poly (k : Type u) [Field k] (v : Type u) :
    Γ(affine_space k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).inv.appTop).hom

private theorem iso_inv_hom_appTop_id {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem iso_hom_inv_appTop_id {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem poly_to_sections_unfold (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    poly_to_global_sections k v p =
      (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem sections_to_poly_unfold (k : Type u) [Field k] (v : Type u)
    (s : Γ(affine_space k v, ⊤)) :
    global_sections_to_poly k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).inv.appTop s) := rfl

theorem sections_poly_left_inverse (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(global_sections_to_poly k v) ⇑(poly_to_global_sections k v) := by
  intro p
  rw [poly_to_sections_unfold, sections_to_poly_unfold, iso_inv_hom_appTop_id]
  simp

theorem sections_poly_right_inverse (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(global_sections_to_poly k v) ⇑(poly_to_global_sections k v) := by
  intro s
  rw [sections_to_poly_unfold, poly_to_sections_unfold, Iso.hom_inv_id_apply,
    iso_hom_inv_appTop_id]

def poly_ring_equiv_global_sections (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(affine_space k v, ⊤) where
  toFun := poly_to_global_sections k v
  invFun := global_sections_to_poly k v
  left_inv := sections_poly_left_inverse k v
  right_inv := sections_poly_right_inverse k v
  map_mul' := map_mul (poly_to_global_sections k v)
  map_add' := map_add (poly_to_global_sections k v)

theorem poly_ring_equiv_apply (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    poly_ring_equiv_global_sections k v p =
      (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem poly_ring_equiv_symm_apply (k : Type u) [Field k] (v : Type u)
    (s : Γ(affine_space k v, ⊤)) :
    (poly_ring_equiv_global_sections k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).inv.appTop s) := rfl

private theorem coord_to_X_under_spec_iso (k : Type u) [Field k] (v : Type u) (i : v) :
    (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem poly_to_coord_X (k : Type u) [Field k] (v : Type u) (i : v) :
    poly_ring_equiv_global_sections k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [poly_ring_equiv_apply, ← coord_to_X_under_spec_iso k v i, iso_hom_inv_appTop_id]

@[simp]
theorem coord_to_poly_X (k : Type u) [Field k] (v : Type u) (i : v) :
    (poly_ring_equiv_global_sections k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← poly_to_coord_X k v i, RingEquiv.symm_apply_apply]

theorem poly_to_coord_C (k : Type u) [Field k] (v : Type u) (c : k) :
    poly_ring_equiv_global_sections k v (MvPolynomial.C c) =
      (affine_space_projection k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [poly_ring_equiv_apply]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).inv.appTop
      ((affine_space_projection k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, iso_hom_inv_appTop_id]

theorem basic_open_poly_eq_preimage (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (affine_space k v).basicOpen (poly_ring_equiv_global_sections k v p) =
      (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [poly_ring_equiv_apply, Scheme.preimage_basicOpen]
  rfl

theorem basic_open_poly_eq_prime_spectrum (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (affine_space k v).basicOpen (poly_ring_equiv_global_sections k v p) =
      (affine_space_spec_iso_ideal_sheaf_smooth_resolution_3 k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [basic_open_poly_eq_preimage, basicOpen_eq_of_affine]

end ideal_sheaf_smooth_resolution

end
