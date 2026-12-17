import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace ideal_sheaf_smooth_resolution

variable {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens} {n : Type u}

noncomputable def ring_hom_from_scheme_map (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    Γ(X, W) →+* Γ(Y, V) :=
  (W.topIso.inv ≫ (g ≫ (AffineSpace n W.toScheme ↘ W.toScheme)).appTop ≫ V.topIso.hom).hom

noncomputable def coordinate_function_ideal_sheaf_smooth_resolution_4 (g : V.toScheme ⟶ AffineSpace n W.toScheme) (j : n) : Γ(Y, V) :=
  V.topIso.hom.hom (g.appTop.hom (AffineSpace.coord (S := W.toScheme) j))

noncomputable def eval_ring_hom_from_affine_map (h_witness_22 : IsAffineOpen W) (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    MvPolynomial n Γ(X, W) →+* Γ(Y, V) :=
  MvPolynomial.eval₂Hom (ring_hom_from_scheme_map g) (coordinate_function_ideal_sheaf_smooth_resolution_4 g)

theorem eval_ring_hom_sends_X (hW : IsAffineOpen W) (g : V.toScheme ⟶ AffineSpace n W.toScheme) (j : n) :
    eval_ring_hom_from_affine_map hW g (MvPolynomial.X j) = coordinate_function_ideal_sheaf_smooth_resolution_4 g j := by
  simp [eval_ring_hom_from_affine_map]

private theorem resLE_appTop_decomposition {X' Y' : Scheme.{u}} (h : Y' ⟶ X') (W' : X'.Opens)
    (V' : Y'.Opens) (e : V' ≤ h ⁻¹ᵁ W') :
    (h.resLE W' V' e).appTop = W'.topIso.hom ≫ h.appLE W' V' e ≫ V'.topIso.inv := by
  simp

private theorem resLE_appLE_via_topIso {X' Y' : Scheme.{u}} (h : Y' ⟶ X') (W' : X'.Opens) (V' : Y'.Opens)
    (e : V' ≤ h ⁻¹ᵁ W') :
    W'.topIso.inv ≫ (h.resLE W' V' e).appTop ≫ V'.topIso.hom = h.appLE W' V' e := by
  rw [resLE_appTop_decomposition]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem eval_hom_comp_C_eq_appLE (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    (eval_ring_hom_from_affine_map hW g).comp (MvPolynomial.C : Γ(X, W) →+* MvPolynomial n Γ(X, W)) =
      (h.appLE W V e).hom := by
  have key : ring_hom_from_scheme_map g = (h.appLE W V e).hom := by
    simp only [ring_hom_from_scheme_map, hg, resLE_appLE_via_topIso]
  refine RingHom.ext fun a => ?_
  have h1 : eval_ring_hom_from_affine_map hW g (MvPolynomial.C a) = ring_hom_from_scheme_map g a := by simp [eval_ring_hom_from_affine_map]
  rw [RingHom.comp_apply, h1, key]

theorem eval_hom_sends_C (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) (a : Γ(X, W)) :
    eval_ring_hom_from_affine_map hW g (MvPolynomial.C a) = (h.appLE W V e).hom a :=
  RingHom.congr_fun (eval_hom_comp_C_eq_appLE hW h e g hg) a

@[reducible]
noncomputable def algebra_from_affine_map (hW : IsAffineOpen W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) :=
  (eval_ring_hom_from_affine_map hW g).toAlgebra

theorem algebra_instance_compat (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    letI : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
    IsScalarTower Γ(X, W) (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  show (h.appLE W V e).hom a = eval_ring_hom_from_affine_map hW g (algebraMap Γ(X, W) (MvPolynomial n Γ(X, W)) a)
  rw [MvPolynomial.algebraMap_eq, eval_hom_sends_C hW h e g hg]

private theorem etale_of_eq {R S : Type u} [CommRing R] [CommRing S] {f f' : R →+* S}
    (h : f = f') (hf : @Algebra.Etale R S _ _ f.toAlgebra) :
    @Algebra.Etale R S _ _ f'.toAlgebra := by
  subst h
  exact hf

private theorem ring_hom_etale_implies_algebra_etale {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (h : RingHom.Etale f) : @Algebra.Etale R S _ _ f.toAlgebra := h

private theorem etale_invariant_under_iso {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] (sieve_normalization_constant : R' ≃+* R) (f : R →+* S) (C_times_plus_T_pow : S ≃+* S')
    (hf : @Algebra.Etale R S _ _ f.toAlgebra) :
    @Algebra.Etale R' S' _ _ (((C_times_plus_T_pow : S →+* S').comp (f.comp (sieve_normalization_constant : R' →+* R))).toAlgebra) := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.Etale R S := hf
  let : Algebra R' R := (sieve_normalization_constant : R' →+* R).toAlgebra
  let : Algebra R S' := ((C_times_plus_T_pow : S →+* S').comp f).toAlgebra
  let : Algebra R' S' := ((C_times_plus_T_pow : S →+* S').comp (f.comp (sieve_normalization_constant : R' →+* R))).toAlgebra
  have : IsScalarTower R' R S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R' := inferInstance
  have : Algebra.Etale R' R :=
    Algebra.Etale.of_equiv (R := R') (A := R') (AlgEquiv.ofRingEquiv (f := sieve_normalization_constant) fun _ => rfl)
  have : Algebra.Etale R S' :=
    Algebra.Etale.of_equiv (R := R) (A := S) (AlgEquiv.ofRingEquiv (f := C_times_plus_T_pow) fun _ => rfl)
  exact Algebra.Etale.comp R' R S'

private theorem app_top_comp_eq {A B C : Scheme.{u}} (f : A ⟶ B) (k : B ⟶ C) (z : Γ(C, ⊤)) :
    (f ≫ k).appTop.hom z = f.appTop.hom (k.appTop.hom z) :=
  congrArg (fun m : Γ(C, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom m z) (Scheme.Hom.comp_appTop f k)

private theorem spec_map_appTop_compat {R S : CommRingCat.{u}} (u : R ⟶ S) (a : R) :
    (Spec.map u).appTop.hom ((Scheme.ΓSpecIso R).inv.hom a) =
      (Scheme.ΓSpecIso S).inv.hom (u.hom a) :=
  (congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m a)
    (Scheme.ΓSpecIso_inv_naturality u)).symm

private theorem isoSpec_appTop_inv_gammaSpec (Z : Scheme.{u}) [IsAffine Z] (a : Γ(Z, ⊤)) :
    Z.isoSpec.hom.appTop.hom ((Scheme.ΓSpecIso Γ(Z, ⊤)).inv.hom a) = a := by
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
  exact congrArg (fun m : Γ(Z, ⊤) ⟶ Γ(Z, ⊤) => CommRingCat.Hom.hom m a)
    (Scheme.ΓSpecIso Γ(Z, ⊤)).inv_hom_id

private noncomputable def affine_open_iso_spec {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W') :
    W'.toScheme ≅ Spec Γ(X', W') :=
  haveI : IsAffine W'.toScheme := hW
  W'.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso W'.topIso.symm.op

private theorem affine_open_iso_spec_appTop_compat {X' : Scheme.{u}} {W' : X'.Opens}
    (hW : IsAffineOpen W') (a : Γ(X', W')) :
    (affine_open_iso_spec hW).hom.appTop.hom ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) =
      W'.topIso.inv.hom a := by
  have : IsAffine W'.toScheme := hW
  show (W'.toScheme.isoSpec.hom ≫ Spec.map W'.topIso.symm.hom).appTop.hom
      ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) = W'.topIso.inv.hom a
  rw [app_top_comp_eq, spec_map_appTop_compat, isoSpec_appTop_inv_gammaSpec]
  rfl

private noncomputable def away_spec_iso_polynomial_spec {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) :
    AffineSpace m W'.toScheme ≅ Spec (CommRingCat.of (MvPolynomial m Γ(X', W'))) :=
  (AffineSpace.functor.obj (Opposite.op m)).mapIso (affine_open_iso_spec hW) ≪≫
    AffineSpace.SpecIso m Γ(X', W')

private theorem affine_space_iso_coord_X_maps_to_coord {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) (j : m) :
    (away_spec_iso_polynomial_spec hW m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
          (MvPolynomial.X j)) =
      AffineSpace.coord W'.toScheme j := by
  have key : (AffineSpace.SpecIso m Γ(X', W')).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.X j)) = AffineSpace.coord (Spec Γ(X', W')) j := by
    rw [← AffineSpace.SpecIso_inv_appTop_coord, ← app_top_comp_eq, Iso.hom_inv_id]
    simp
  show ((AffineSpace.map m (affine_open_iso_spec hW).hom) ≫
      (AffineSpace.SpecIso m Γ(X', W')).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.X j)) = AffineSpace.coord W'.toScheme j
  rw [app_top_comp_eq, key, AffineSpace.map_appTop_coord]

private theorem affine_space_iso_coord_C_maps_to_base {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) (a : Γ(X', W')) :
    (away_spec_iso_polynomial_spec hW m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
          (MvPolynomial.C a)) =
      (AffineSpace m W'.toScheme ↘ W'.toScheme).appTop.hom (W'.topIso.inv.hom a) := by
  have h1 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(X', W') →+* MvPolynomial m Γ(X', W')))).appTop.hom
        ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a) :=
    spec_map_appTop_compat _ a
  have key : (AffineSpace.SpecIso m Γ(X', W')).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a)) =
      (AffineSpace m (Spec Γ(X', W')) ↘ Spec Γ(X', W')).appTop.hom
        ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) := by
    rw [← h1, ← app_top_comp_eq, ← AffineSpace.SpecIso_inv_over, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  show ((AffineSpace.map m (affine_open_iso_spec hW).hom) ≫
      (AffineSpace.SpecIso m Γ(X', W')).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a)) =
      (AffineSpace m W'.toScheme ↘ W'.toScheme).appTop.hom (W'.topIso.inv.hom a)
  rw [app_top_comp_eq, key, ← app_top_comp_eq, AffineSpace.map_over, app_top_comp_eq,
    affine_open_iso_spec_appTop_compat]

theorem etale_mv_polynomial_algebra_inst (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) [Etale g] :
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
    Algebra.Etale (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  have jacobian_nondegenerate : Etale (g ≫ (away_spec_iso_polynomial_spec hW n).hom) := inferInstance
  have hr : RingHom.Etale (g ≫ (away_spec_iso_polynomial_spec hW n).hom).appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp jacobian_nondegenerate
  have hAlg := ring_hom_etale_implies_algebra_etale _ hr
  have h2 := etale_invariant_under_iso
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).symm.commRingCatIsoToRingEquiv
    (g ≫ (away_spec_iso_polynomial_spec hW n).hom).appTop.hom V.topIso.commRingCatIsoToRingEquiv hAlg
  refine etale_of_eq ?_ h2
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · have hC : eval_ring_hom_from_affine_map hW g (MvPolynomial.C a) = ring_hom_from_scheme_map g a := by simp [eval_ring_hom_from_affine_map]
    show V.topIso.hom.hom ((g ≫ (away_spec_iso_polynomial_spec hW n).hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).inv.hom
          (MvPolynomial.C a))) = eval_ring_hom_from_affine_map hW g (MvPolynomial.C a)
    rw [app_top_comp_eq, affine_space_iso_coord_C_maps_to_base, ← app_top_comp_eq, hC]
    rfl
  · show V.topIso.hom.hom ((g ≫ (away_spec_iso_polynomial_spec hW n).hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).inv.hom
          (MvPolynomial.X j))) = eval_ring_hom_from_affine_map hW g (MvPolynomial.X j)
    rw [app_top_comp_eq, affine_space_iso_coord_X_maps_to_coord]
    simp [eval_ring_hom_from_affine_map, coordinate_function_ideal_sheaf_smooth_resolution_4]

theorem etale_mv_polynomial_algebra_inst_finite (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) [Etale g] :
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
    Algebra.FormallyEtale (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
  have : Algebra.Etale (MvPolynomial n Γ(X, W)) Γ(Y, V) := etale_mv_polynomial_algebra_inst hW hV g
  infer_instance

end ideal_sheaf_smooth_resolution
