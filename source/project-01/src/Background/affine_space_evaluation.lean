import Mathlib
import Background.kahler_differential_basis
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem presheaf_map_composition_compat_ideal_sheaf_smooth_resolution_3 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, Scheme.presheaf_map_eq_of_opens_eq X₁ (g₁ ≫ g₂) g₃]

private theorem appLE_topIso_compat {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (V : X₁.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y₁.Opens)) :
    (V.ι ≫ f).appTop ≫ V.topIso.hom = f.appLE ⊤ V hV := by
  have hR : f.appLE ⊤ V hV = f.app ⊤ ≫ X₁.presheaf.map (homOfLE hV).op := rfl
  simp
  rw [hR]
  exact presheaf_map_composition_compat_ideal_sheaf_smooth_resolution_3 _ _ _ _

theorem appLE_topIso_inv_compat {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ V hV ≫ V.topIso.inv = (V.ι ≫ f).appTop := by
  rw [← appLE_topIso_compat f V hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]

def affine_space_global_sections_ring_hom (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(affine_space_scheme k m, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

def tale_chart_data.coeff_in_W_of_sum_mem (c : tale_chart_data p U m) (j : Fin m) : Γ(X, U) :=
  U.topIso.hom.hom
    (c.map.appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))

theorem tale_chart_data.eq_algebraMap_X (c : tale_chart_data p U m) (j : Fin m) :
    c.coeff_in_W_of_sum_mem j =
      U.topIso.hom.hom
        (c.map.appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :=
  rfl

def tale_chart_data.away_localization_ring_hom (c : tale_chart_data p U m) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U) :=
  (U.topIso.hom.hom.comp c.map.appTop.hom).comp (affine_space_global_sections_ring_hom k m)

theorem tale_chart_data.affine_space_eval_ring_hom_def (c : tale_chart_data p U m) :
    c.away_localization_ring_hom = (U.topIso.hom.hom.comp c.map.appTop.hom).comp (affine_space_global_sections_ring_hom k m) :=
  rfl

private theorem iso_appTop_inv_id {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (Scheme.Hom.appTop e.hom).hom ((Scheme.Hom.appTop e.inv).hom x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom = 𝟙 Γ(A, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
    simp
  have h2 := congrArg (fun f : Γ(A, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom f x) h
  simpa using h2

private theorem spec_iso_coord_X_correspondence (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)))
      = ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom
          (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n))) := by
  exact AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) (ULift.up j)

private theorem affine_space_coord_X_maps_to_coord (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    affine_space_global_sections_ring_hom K n (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n)))
      = AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)) := by
  simp only [affine_space_global_sections_ring_hom, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← spec_iso_coord_X_correspondence K n j]
  exact iso_appTop_inv_id _ _

@[simp] theorem tale_chart_data.eval_ring_hom_X_maps_to_coord (c : tale_chart_data p U m) (j : Fin m) :
    c.away_localization_ring_hom (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.coeff_in_W_of_sum_mem j := by
  rw [tale_chart_data.affine_space_eval_ring_hom_def, tale_chart_data.eq_algebraMap_X]
  simp only [RingHom.comp_apply, affine_space_coord_X_maps_to_coord]

private theorem spec_iso_comp_spec_map_C (K : Type u) [Field K] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) =
      affine_space_structure_morphism K n := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      affine_space_structure_morphism K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

theorem tale_chart_data.eval_ring_hom_comp_C (c : tale_chart_data p U m) :
    c.away_localization_ring_hom.comp (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) =
      structure_morphism_ring_hom k p U := by
  have hC : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop ≫
            c.map.appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_subset_preimage_top k p U) := by
    rw [← Category.assoc, hC, Category.assoc,
      ← Category.assoc _ _ (c.map.appTop ≫ U.topIso.hom), ← Scheme.Hom.comp_appTop,
      spec_iso_comp_spec_map_C k m, ← Category.assoc _ _ U.topIso.hom,
      ← Scheme.Hom.comp_appTop, c.tale_chart_commute, appLE_topIso_compat p U (open_subset_preimage_top k p U)]
  have h := congrArg CommRingCat.Hom.hom key
  exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem tale_chart_data.eval_ring_hom_C_pointwise (c : tale_chart_data p U m) (a : k) :
    c.away_localization_ring_hom (MvPolynomial.C a) = structure_morphism_ring_hom k p U a :=
  DFunLike.congr_fun (tale_chart_data.eval_ring_hom_comp_C c) a

theorem tale_chart_data.chart_algebra_etale (c : tale_chart_data p U m) (hU : IsAffineOpen U) :
    c.away_localization_ring_hom.Etale := by
  have h_affine_open_5 : IsAffine U.toScheme := hU
  have jacobian_nondegenerate : AlgebraicGeometry.Etale c.map := c.etale_map
  have h_is_affine : IsAffine (affine_space_scheme k m) := inferInstance
  have h_product_rule : IsIso (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom) :=
    inferInstanceAs (IsIso
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.app ⊤))
  have etale_respects_iso : RingHom.RespectsIso @RingHom.Etale := RingHom.Etale.respectsIso
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : RingHom.Etale (Scheme.Hom.appTop c.map).hom :=
    AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine.mp c.etale_map
  exact (etale_respects_iso.cancel_left_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv)
      (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
    ((etale_respects_iso.cancel_left_isIso
        (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom)
        (Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
      ((etale_respects_iso.cancel_right_isIso (Scheme.Hom.appTop c.map) U.topIso.hom).mpr map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))

@[reducible] def tale_chart_data.algebra (c : tale_chart_data p U m) :
    Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
  c.away_localization_ring_hom.toAlgebra

theorem tale_chart_data.chart_algebra_map_eq (c : tale_chart_data p U m) :
    @algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra = c.away_localization_ring_hom :=
  rfl

theorem tale_chart_data.chart_algebra_etale_via_instance (c : tale_chart_data p U m) (hU : IsAffineOpen U) :
    @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h : c.away_localization_ring_hom.Etale := tale_chart_data.chart_algebra_etale c hU
  exact h

theorem tale_chart_data.chart_algebra_formally_etale (c : tale_chart_data p U m) (hU : IsAffineOpen U) :
    @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h := tale_chart_data.chart_algebra_etale_via_instance c hU
  exact h.1

theorem tale_chart_data.chart_scalar_tower (c : tale_chart_data p U m) :
    @IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
      (@Algebra.toSMul k (MvPolynomial (ULift.{u} (Fin m)) k) _ _ _)
      (@Algebra.toSMul (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra)
      (@Algebra.toSMul k Γ(X, U) _ _ (structure_morphism_algebra k p U)) := by
  let w_algebra_inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let alg_struct_4 : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  exact (tale_chart_data.eval_ring_hom_C_pointwise c x).symm

private theorem ideal_map_topIso_inv_injective {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (left_kernel_of_one_minus_eps : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have fiber_product_construction : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact Iso.inv_hom_id_apply V.topIso x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, fiber_product_construction, Ideal.map_id]
  rw [← key J₁, left_kernel_of_one_minus_eps, key J₂]

private theorem appLE_top_iso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.presheaf_map_eq_of_opens_eq X₁ _ _

theorem tale_chart_data.ideal_sheaf_data_span (c : tale_chart_data p U m) (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (S : Finset (Fin m))
    (h : ideal_sheaf_data_restrict I U = c.pullback_ideal S) :
    I.ideal ⟨U, hU⟩ = Ideal.span (c.coeff_in_W_of_sum_mem '' (S : Set (Fin m))) := by
  have h_affine_open_5 : IsAffine U.toScheme := hU
  have e : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro x _
    exact x.2
  have hL : (ideal_sheaf_data_restrict I U).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩) := by
    rw [ideal_sheaf_data_restrict_eq_comap, ← appLE_top_iso_inv U e]
    exact Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I U.ι ⟨U, hU⟩
      ⟨⊤, isAffineOpen_top U.toScheme⟩ e
  have hR : (c.pullback_ideal S).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.coeff_in_W_of_sum_mem '' (S : Set (Fin m)))) := by
    rw [tale_chart_data.pullback_ideal_eq, Scheme.IdealSheafData.comap_ideal_top_eq_ideal_map_appTop,
      coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top_eq_id,
      Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
    refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
    exact (Iso.hom_inv_id_apply U.topIso _).symm
  have hfin : Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩)
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.coeff_in_W_of_sum_mem '' (S : Set (Fin m)))) := by
    rw [← hL, ← hR, h]
  exact ideal_map_topIso_inv_injective U hfin

theorem tale_chart_data.chart_aeval_eq (c : tale_chart_data p U m) (j : Fin m) :
    @integral_closure_kahler_differential.coeff_in_W_of_sum_mem k _ (ULift.{u} (Fin m)) Γ(X, U) _ c.algebra
      (ULift.up j : ULift.{u} (Fin m)) = c.coeff_in_W_of_sum_mem j := by
  have h : c.away_localization_ring_hom (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.coeff_in_W_of_sum_mem j :=
    tale_chart_data.eval_ring_hom_X_maps_to_coord c j
  exact h

end ideal_sheaf_smooth_resolution
