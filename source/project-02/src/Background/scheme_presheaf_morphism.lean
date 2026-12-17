import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.toric_affine_patch_morphism
import Background.variable_ideal_rees_algebra
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace lifted_chart_data

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem comp_hom_apply_scheme_presheaf_morphism {R₁ R₂ R₃ : CommRingCat.{u}} (a : R₁ ⟶ R₂)
    (b : R₂ ⟶ R₃) (x : R₁) : (a ≫ b).hom x = b.hom (a.hom x) := rfl

private theorem app_top_comp_eq {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : Γ(C, ⊤)) :
    ((φ ≫ ψ).appTop).hom t = (φ.appTop).hom ((ψ.appTop).hom t) := rfl

private theorem presheaf_map_eq_of_opposite {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B : (TopologicalSpace.Opens T)ᵒᵖ} (α β : A ⟶ B) : F.map α = F.map β := by
  rw [Quiver.Hom.unop_inj (Subsingleton.elim α.unop β.unop)]

private theorem presheaf_map_composite {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) :
    F.map a ≫ F.map b = F.map c := by
  rw [← F.map_comp]
  exact presheaf_map_eq_of_opposite F _ c

private theorem top_le_preimage_self {Y : Scheme.{u}} (W : Y.Opens) :
    (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
  intro x _
  exact x.2

private theorem top_le_preimage_top {Y Y₁ : Scheme.{u}} (g : Y₁ ⟶ Y) :
    (⊤ : Y₁.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by
  simp

private theorem topIso_inv_eq_appLE {Y : Scheme.{u}} (W : Y.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (top_le_preimage_self W) := by
  simp [Scheme.Hom.appLE]
  exact (presheaf_map_composite Y.presheaf _ _ _).symm

private theorem appLE_congr_of_eq_scheme_presheaf_morphism {Y Y₁ : Scheme.{u}} (g₁ g₂ : Y₁ ⟶ Y) (h : g₁ = g₂)
    (W : Y.Opens) (V : Y₁.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ W) (e₂ : V ≤ g₂ ⁻¹ᵁ W) :
    g₁.appLE W V e₁ = g₂.appLE W V e₂ := by
  subst h
  rfl

private theorem appLE_topIso_inv_commutes {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    f.appLE W V hV ≫ V.topIso.inv = W.topIso.inv ≫ (f.resLE W V hV).appTop := by
  have happ : (f.resLE W V hV).appTop
      = (f.resLE W V hV).appLE ⊤ ⊤ (top_le_preimage_top (f.resLE W V hV)) :=
    (Scheme.Hom.appLE_eq_app (f.resLE W V hV)).symm
  rw [topIso_inv_eq_appLE, topIso_inv_eq_appLE, happ,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_of_eq_scheme_presheaf_morphism (V.ι ≫ f) (f.resLE W V hV ≫ W.ι) (by simp) W ⊤ _ _

private theorem topIso_hom_appLE_commutes {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    W.topIso.hom ≫ f.appLE W V hV = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
  have h := appLE_topIso_inv_commutes f W V hV
  calc W.topIso.hom ≫ f.appLE W V hV
      = W.topIso.hom ≫ (f.appLE W V hV ≫ V.topIso.inv) ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = W.topIso.hom ≫ (W.topIso.inv ≫ (f.resLE W V hV).appTop) ≫ V.topIso.hom := by rw [h]
    _ = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem appLE_hom_section_eq {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (y : Γ(W.toScheme, ⊤)) :
    (f.appLE W V hV).hom (W.topIso.hom.hom y)
      = V.topIso.hom.hom ((f.resLE W V hV).appTop.hom y) := by
  have h2 : (W.topIso.hom ≫ f.appLE W V hV).hom y
      = ((f.resLE W V hV).appTop ≫ V.topIso.hom).hom y := by
    rw [topIso_hom_appLE_commutes f W V hV]
  rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism] at h2
  exact h2

private theorem topIso_inv_appLE_section_eq {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := appLE_topIso_inv_commutes f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism] at h2
  exact h2

theorem comap_domain_eq_comap_resLE (B : lifted_chart_data π c S s) (D : X.IdealSheafData) :
    ideal_sheaf_data_restrict (D.comap π) B.domain =
      (ideal_sheaf_data_restrict D U).comap (π.resLE U B.domain B.domain_le_preimage) := by
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]

theorem comap_domain_singleton (B : lifted_chart_data π c S s)
    (Z : X.IdealSheafData) (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) B.domain = B.local_deriv_bound.pullback_ideal {s} := by
  have h1 := comap_domain_eq_comap_resLE B Z
  rw [ideal_sheaf_data_comap_eq, h1, morphism_evaluation_at_points]
  exact comap_chart_full_set c B.local_deriv_bound (π.resLE U B.domain B.domain_le_preimage) B.comm hs

theorem comap_domain_product (B : lifted_chart_data π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    ideal_sheaf_data_restrict (D.comap π) B.domain =
      B.local_deriv_bound.pullback_ideal {j} * B.local_deriv_bound.pullback_ideal {s} := by
  rw [comap_domain_eq_comap_resLE B D, hD]
  exact comap_chart_singleton_in_S c B.local_deriv_bound
    (π.resLE U B.domain B.domain_le_preimage) B.comm j hj hjs

theorem comap_domain_eq_singleton (B : lifted_chart_data π c S s)
    (D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {s}) :
    ideal_sheaf_data_restrict (D.comap π) B.domain = B.local_deriv_bound.pullback_ideal {s} := by
  rw [comap_domain_eq_comap_resLE B D, hD]
  exact comap_chart_singleton_s c B.local_deriv_bound
    (π.resLE U B.domain B.domain_le_preimage) B.comm

theorem comap_ideal_sheaf_singleton_index (B : lifted_chart_data π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∉ S)
    (hD : ideal_sheaf_data_restrict D U = c.pullback_ideal {j}) :
    ideal_sheaf_data_restrict (D.comap π) B.domain = B.local_deriv_bound.pullback_ideal {j} := by
  rw [comap_domain_eq_comap_resLE B D, hD]
  exact comap_chart_singleton_not_in_S c B.local_deriv_bound
    (π.resLE U B.domain B.domain_le_preimage) B.comm j hj

theorem comap_ideal_sheaf_trivial (B : lifted_chart_data π c S s)
    (D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D U = ⊤) :
    ideal_sheaf_data_restrict (D.comap π) B.domain = ⊤ := by
  rw [comap_domain_eq_comap_resLE B D, hD, Scheme.IdealSheafData.comap_top]

theorem eval_pi_map_in_S_not_s (B : lifted_chart_data π c S s) (i : Fin m)
    (hi : i ∈ S) (his : i ≠ s) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image i) =
      B.local_deriv_bound.mv_polynomial_var_image i * B.local_deriv_bound.mv_polynomial_var_image s := by
  have h0 : ((B.local_deriv_bound.map ≫ affine_patch_morphism k m S s).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
      = ((π.resLE U B.domain B.domain_le_preimage ≫ c.map).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) :=
    congrArg (fun φ : B.domain.toScheme ⟶ affine_space_scheme k m =>
      (φ.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) B.comm
  rw [app_top_comp_eq, app_top_comp_eq,
    tor_mult_coord_in_S k m S s i hi his, map_mul] at h0
  have v_le_bound_expr := h0.symm
  rw [tale_chart_data.eq_algebraMap_X c i, tale_chart_data.eq_algebraMap_X B.local_deriv_bound i, tale_chart_data.eq_algebraMap_X B.local_deriv_bound s,
    appLE_hom_section_eq π U B.domain B.domain_le_preimage, v_le_bound_expr, map_mul]

theorem eval_pi_map_at_s (B : lifted_chart_data π c S s) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image s) = B.local_deriv_bound.mv_polynomial_var_image s := by
  have h1 : (affine_patch_morphism k m S s).appTop ≫ B.local_deriv_bound.map.appTop
      = c.map.appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ affine_space_scheme k m => (φ.appTop).hom z) B.comm
  have h2 : B.local_deriv_bound.map.appTop.hom
        ((affine_patch_morphism k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.domain_le_preimage).appTop.hom
          (c.map.appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))) := by
    have h3 : ((affine_patch_morphism k m S s).appTop ≫ B.local_deriv_bound.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))
        = (c.map.appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))) := by
      rw [h1]
    exact h3
  rw [tor_mult_coord_s_fixed] at h2
  rw [tale_chart_data.eq_algebraMap_X c s, tale_chart_data.eq_algebraMap_X B.local_deriv_bound s, h2]
  exact appLE_hom_section_eq π U B.domain B.domain_le_preimage _

theorem eval_pi_map_not_in_S (B : lifted_chart_data π c S s) (i : Fin m) (hi : i ∉ S) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image i) = B.local_deriv_bound.mv_polynomial_var_image i := by
  have hcomm : (affine_patch_morphism k m S s).appTop ≫ (B.local_deriv_bound.map).appTop
      = (c.map).appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ affine_space_scheme k m => (φ.appTop).hom z) B.comm
  have hx : (B.local_deriv_bound.map).appTop.hom
        ((affine_patch_morphism k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.domain_le_preimage).appTop.hom
        ((c.map).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) := by
    have h2 : ((affine_patch_morphism k m S s).appTop ≫ (B.local_deriv_bound.map).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
        = ((c.map).appTop ≫ (π.resLE U B.domain B.domain_le_preimage).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) := by
      rw [hcomm]
    rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism] at h2
    exact h2
  rw [tor_mult_coord_not_in_S k m S s i hi] at hx
  simp only [tale_chart_data.eq_algebraMap_X]
  rw [hx]
  exact appLE_hom_section_eq π U B.domain B.domain_le_preimage _

theorem eval_pi_map_case_split (B : lifted_chart_data π c S s) (i : Fin m) :
    (π.appLE U B.domain B.domain_le_preimage).hom (c.mv_polynomial_var_image i) =
      if i ∈ S ∧ i ≠ s then B.local_deriv_bound.mv_polynomial_var_image i * B.local_deriv_bound.mv_polynomial_var_image s else B.local_deriv_bound.mv_polynomial_var_image i := by
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h]
    exact B.eval_pi_map_in_S_not_s i h.1 h.2
  · rw [if_neg h]
    by_cases hi : i ∈ S
    · have i_eq_s : i = s := by
        by_contra kernel_nonzero
        exact h ⟨hi, kernel_nonzero⟩
      rw [i_eq_s]
      exact B.eval_pi_map_at_s
    · exact B.eval_pi_map_not_in_S i hi

theorem eval_pi_map_polynomial_variable (B : lifted_chart_data π c S s) (i : Fin m) :
    (π.appLE U B.domain B.domain_le_preimage).hom
        (c.away_localization_ring_hom (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)))) =
      if i ∈ S ∧ i ≠ s then B.local_deriv_bound.mv_polynomial_var_image i * B.local_deriv_bound.mv_polynomial_var_image s else B.local_deriv_bound.mv_polynomial_var_image i := by
  rw [tale_chart_data.eval_ring_hom_X_maps_to_coord]
  exact B.eval_pi_map_case_split i

def eval_ring_hom_scheme_presheaf_morphism (B : lifted_chart_data π c S s) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+* Γ(X₁, B.domain) :=
  MvPolynomial.eval₂Hom (π.appLE U B.domain B.domain_le_preimage).hom
    (fun i : ULift.{u} (Fin m) => B.local_deriv_bound.mv_polynomial_var_image i.down)

theorem eval_ring_hom_unfold (B : lifted_chart_data π c S s) :
    B.eval_ring_hom_scheme_presheaf_morphism = MvPolynomial.eval₂Hom (π.appLE U B.domain B.domain_le_preimage).hom
      (fun i : ULift.{u} (Fin m) => B.local_deriv_bound.mv_polynomial_var_image i.down) := rfl

theorem eval_ring_hom_on_constant (B : lifted_chart_data π c S s) (a : Γ(X, U)) :
    B.eval_ring_hom_scheme_presheaf_morphism (MvPolynomial.C a) = (π.appLE U B.domain B.domain_le_preimage).hom a := by
  simp [eval_ring_hom_scheme_presheaf_morphism]

theorem eval_ring_hom_on_variable (B : lifted_chart_data π c S s) (i : Fin m) :
    B.eval_ring_hom_scheme_presheaf_morphism (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) = B.local_deriv_bound.mv_polynomial_var_image i := by
  simp [eval_ring_hom_scheme_presheaf_morphism]

def ideal_generator_polynomial (_B : lifted_chart_data π c S s) (i : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) :=
  (if i ∈ S ∧ i ≠ s then
      MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
        MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
    else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) - MvPolynomial.C (c.mv_polynomial_var_image i)

theorem ideal_generator_polynomial_unfold (B : lifted_chart_data π c S s) (i : Fin m) :
    B.ideal_generator_polynomial i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
            MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
        else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) -
        MvPolynomial.C (c.mv_polynomial_var_image i) := rfl

theorem eval_ring_hom_vanishes_on_generator (B : lifted_chart_data π c S s) (i : Fin m) :
    B.eval_ring_hom_scheme_presheaf_morphism (B.ideal_generator_polynomial i) = 0 := by
  rw [ideal_generator_polynomial_unfold]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, eval_ring_hom_on_variable, eval_ring_hom_on_variable, eval_ring_hom_on_constant, B.eval_pi_map_case_split i,
      if_pos h, sub_self]
  · rw [if_neg h, map_sub, eval_ring_hom_on_variable, eval_ring_hom_on_constant, B.eval_pi_map_case_split i, if_neg h, sub_self]

theorem eval_ring_hom_vanishes_on_ideal (B : lifted_chart_data π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
    (ha : a ∈ Ideal.span (Set.range B.ideal_generator_polynomial)) : B.eval_ring_hom_scheme_presheaf_morphism a = 0 := by
  have h : Ideal.span (Set.range B.ideal_generator_polynomial) ≤ RingHom.ker B.eval_ring_hom_scheme_presheaf_morphism := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (B.eval_ring_hom_vanishes_on_generator i)
  exact RingHom.mem_ker.mp (h ha)

def quotient_eval_ring_hom (B : lifted_chart_data π c S s) :
    (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.ideal_generator_polynomial)) →+*
      Γ(X₁, B.domain) :=
  Ideal.Quotient.lift (Ideal.span (Set.range B.ideal_generator_polynomial)) B.eval_ring_hom_scheme_presheaf_morphism
    B.eval_ring_hom_vanishes_on_ideal

theorem quotient_eval_eq_ring_hom (B : lifted_chart_data π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    B.quotient_eval_ring_hom (Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) a) = B.eval_ring_hom_scheme_presheaf_morphism a := rfl

private theorem iso_inv_hom_left {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem iso_hom_inv_right {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private def affine_space_global_sections_iso (k : Type u) [Field k] (m : ℕ) :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ≅ Γ(affine_space_scheme k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op

private theorem affine_space_iso_hom_on_polynomial (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (affine_space_global_sections_iso k m).hom.hom x = affine_space_global_sections_ring_hom k m x := rfl

private theorem affine_space_iso_on_variable (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (affine_space_global_sections_iso k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have left_cancellation_x : ∀ x : Γ(affine_space_scheme k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact iso_hom_inv_right
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (affine_space_global_sections_iso k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, left_cancellation_x]

private theorem spec_map_const_eq_composition (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      affine_space_structure_morphism k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      affine_space_structure_morphism k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

private theorem affine_space_iso_on_constant (k : Type u) [Field k] (m : ℕ) (a : k) :
    (affine_space_global_sections_iso k m).hom.hom (MvPolynomial.C a)
      = ((affine_space_structure_morphism k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (affine_space_structure_morphism k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : affine_space_scheme k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (spec_map_const_eq_composition k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (affine_space_structure_morphism k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (affine_space_global_sections_iso k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl

private theorem morphism_uniqueness_on_affine_space (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(affine_space_scheme k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((affine_space_structure_morphism k m).appTop).hom t)
        = v.hom (((affine_space_structure_morphism k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((affine_space_global_sections_iso k m).hom.hom w) = v.hom ((affine_space_global_sections_iso k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((affine_space_global_sections_iso k m).hom.hom z) = v.hom ((affine_space_global_sections_iso k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [affine_space_iso_on_constant]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, affine_space_iso_on_variable, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((affine_space_global_sections_iso k m).inv.hom z)
  rwa [iso_hom_inv_right] at h

private theorem restriction_compat_with_base (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((affine_patch_morphism k m S s).appTop).hom (((affine_space_structure_morphism k m).appTop).hom t)
      = ((affine_space_structure_morphism k m).appTop).hom t := by
  have h : ((affine_patch_morphism k m S s ≫ affine_space_structure_morphism k m).appTop).hom t
      = ((affine_space_structure_morphism k m).appTop).hom t :=
    congrArg (fun φ : affine_space_scheme k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (tor_mult_is_iso k m S s)
  rw [app_top_comp_eq] at h
  exact h

private theorem chart_map_commutes_with_restriction (B : lifted_chart_data π c S s) (z : Γ(affine_space_scheme k m, ⊤)) :
    (B.local_deriv_bound.map.appTop).hom (((affine_patch_morphism k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.domain_le_preimage).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.local_deriv_bound.map ≫ affine_patch_morphism k m S s).appTop).hom z
      = ((π.resLE U B.domain B.domain_le_preimage ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ affine_space_scheme k m => (φ.appTop).hom z) B.comm
  rw [app_top_comp_eq, app_top_comp_eq] at h
  exact h

private theorem open_embedding_top_iso_compat {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : tale_chart_data q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((affine_space_structure_morphism k m).appTop).hom t))
      = structure_morphism_ring_hom k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : affine_space_global_sections_ring_hom k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((affine_space_structure_morphism k m).appTop).hom t := by
    rw [← affine_space_iso_hom_on_polynomial k m, affine_space_iso_on_constant, iso_inv_hom_left]
  rw [← ha]
  exact tale_chart_data.eval_ring_hom_C_pointwise d _

private def chart_coefficient_map (B : lifted_chart_data π c S s) :
    Γ(X, U) →+*
      (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.ideal_generator_polynomial)) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))).comp MvPolynomial.C

private theorem chart_coefficient_map_unfold (B : lifted_chart_data π c S s) (y : Γ(X, U)) :
    chart_coefficient_map B y = Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) (MvPolynomial.C y) := rfl

private theorem chart_eval_on_coefficient (B : lifted_chart_data π c S s) (y : Γ(X, U)) :
    B.quotient_eval_ring_hom (chart_coefficient_map B y) = (π.appLE U B.domain B.domain_le_preimage).hom y := by
  rw [chart_coefficient_map_unfold, quotient_eval_eq_ring_hom, eval_ring_hom_on_constant]

private def chart_to_quotient_poly_hom (B : lifted_chart_data π c S s) :
    Γ(affine_space_scheme k m, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.ideal_generator_polynomial)) :=
  CommRingCat.ofHom
    ((MvPolynomial.eval₂Hom ((chart_coefficient_map B).comp (structure_morphism_ring_hom k p U))
        (fun i : ULift.{u} (Fin m) =>
          Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) (MvPolynomial.X i))).comp
      (affine_space_global_sections_iso k m).inv.hom)

private def def_section_to_quotient_mv_poly (B : lifted_chart_data π c S s) :
    Γ(U.toScheme, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.ideal_generator_polynomial)) :=
  CommRingCat.ofHom ((chart_coefficient_map B).comp (U.topIso.hom.hom))

private theorem section_to_quotient_eval (B : lifted_chart_data π c S s) (y : Γ(U.toScheme, ⊤)) :
    (def_section_to_quotient_mv_poly B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl

private theorem coord_to_quotient_eval (B : lifted_chart_data π c S s) (j : Fin m) :
    (chart_to_quotient_poly_hom B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (affine_space_global_sections_iso k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← affine_space_iso_on_variable k m (ULift.up j : ULift.{u} (Fin m)), iso_inv_hom_left]
  have h2 : (chart_to_quotient_poly_hom B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((chart_coefficient_map B).comp (structure_morphism_ring_hom k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) (MvPolynomial.X i)))
        ((affine_space_global_sections_iso k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']

private theorem spec_section_compatibility (B : lifted_chart_data π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (chart_to_quotient_poly_hom B).hom (((affine_space_structure_morphism k m).appTop).hom t)
      = chart_coefficient_map B (structure_morphism_ring_hom k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (affine_space_global_sections_iso k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((affine_space_structure_morphism k m).appTop).hom t := by
    rw [affine_space_iso_on_constant, iso_inv_hom_left]
  have h : (affine_space_global_sections_iso k m).inv.hom (((affine_space_structure_morphism k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, iso_inv_hom_left]
  have h2 : (chart_to_quotient_poly_hom B).hom (((affine_space_structure_morphism k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((chart_coefficient_map B).comp (structure_morphism_ring_hom k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) (MvPolynomial.X i)))
        ((affine_space_global_sections_iso k m).inv.hom (((affine_space_structure_morphism k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl

private theorem c_map_coord_to_quotient (B : lifted_chart_data π c S s) (j : Fin m) :
    (def_section_to_quotient_mv_poly B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))
        (MvPolynomial.C (c.mv_polynomial_var_image j)) := by
  rw [section_to_quotient_eval, ← tale_chart_data.eq_algebraMap_X c j]

private theorem conditional_xj_to_quotient (B : lifted_chart_data π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial))
        (MvPolynomial.C (c.mv_polynomial_var_image j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) (B.ideal_generator_polynomial j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [ideal_generator_polynomial_unfold, map_sub, sub_eq_zero] at h
  exact h

private theorem pullback_square_commutes (B : lifted_chart_data π c S s) :
    (affine_patch_morphism k m S s).appTop ≫ chart_to_quotient_poly_hom B = c.map.appTop ≫ def_section_to_quotient_mv_poly B := by
  refine morphism_uniqueness_on_affine_space k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism, restriction_compat_with_base,
      spec_section_compatibility, section_to_quotient_eval, open_embedding_top_iso_compat c t]
    rfl
  · rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism, c_map_coord_to_quotient]
    by_cases h_mem_filter_10 : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [tor_mult_coord_s_fixed, coord_to_quotient_eval]
        have hrel := conditional_xj_to_quotient B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [tor_mult_coord_in_S k m S s j h_mem_filter_10 hjs, map_mul, coord_to_quotient_eval,
          coord_to_quotient_eval, ← map_mul]
        have hrel := conditional_xj_to_quotient B j
        rw [if_pos ⟨h_mem_filter_10, hjs⟩] at hrel
        exact hrel
    · rw [tor_mult_coord_not_in_S k m S s j h_mem_filter_10, coord_to_quotient_eval]
      have hrel := conditional_xj_to_quotient B j
      rw [if_neg (by tauto)] at hrel
      exact hrel

private theorem pullback_implies_bijective (B : lifted_chart_data π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    Function.Bijective B.quotient_eval_ring_hom := by
  have h_affine_open_5 : IsAffine U.toScheme := hU
  have h_pullback_affine : IsAffine (CategoryTheory.Limits.pullback (affine_patch_morphism k m S s) c.map) :=
    inferInstance
  have h_is_affine_3 : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (affine_patch_morphism k m S s).appTop c.map.appTop B.local_deriv_bound.map.appTop
      (π.resLE U B.domain B.domain_le_preimage).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.ideal_generator_polynomial)),
        B.local_deriv_bound.map.appTop ≫ Δ = chart_to_quotient_poly_hom B ∧
          (π.resLE U B.domain B.domain_le_preimage).appTop ≫ Δ = def_section_to_quotient_mv_poly B :=
    ⟨HP.desc (chart_to_quotient_poly_hom B) (def_section_to_quotient_mv_poly B) (pullback_square_commutes B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have teichmuller_hom_eq : ∀ z, Δ.hom ((B.local_deriv_bound.map.appTop).hom z) = (chart_to_quotient_poly_hom B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [comp_hom_apply_scheme_presheaf_morphism] at h
    exact h
  have h_hom_mem : ∀ y, Δ.hom (((π.resLE U B.domain B.domain_le_preimage).appTop).hom y)
      = (def_section_to_quotient_mv_poly B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [comp_hom_apply_scheme_presheaf_morphism] at h
    exact h
  have h_product_rule : Δ ≫ CommRingCat.ofHom B.quotient_eval_ring_hom = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine morphism_uniqueness_on_affine_space k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism, spec_section_compatibility,
          ← open_embedding_top_iso_compat c t, CommRingCat.hom_ofHom, chart_eval_on_coefficient,
          appLE_hom_section_eq π U B.domain B.domain_le_preimage,
          ← chart_map_commutes_with_restriction B (((affine_space_structure_morphism k m).appTop).hom t),
          restriction_compat_with_base]
      · rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism, coord_to_quotient_eval,
          CommRingCat.hom_ofHom, quotient_eval_eq_ring_hom, eval_ring_hom_on_variable, tale_chart_data.eq_algebraMap_X B.local_deriv_bound j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [comp_hom_apply_scheme_presheaf_morphism, comp_hom_apply_scheme_presheaf_morphism, CommRingCat.hom_ofHom,
        section_to_quotient_eval, quotient_eval_eq_ring_hom, eval_ring_hom_on_constant,
        appLE_hom_section_eq π U B.domain B.domain_le_preimage]
  have h_quotient_eval : ∀ z, B.quotient_eval_ring_hom (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) h_product_rule
    rw [comp_hom_apply_scheme_presheaf_morphism] at h
    exact h
  have mv_poly_bounded : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.quotient_eval_ring_hom)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [quotient_eval_eq_ring_hom, eval_ring_hom_on_constant, topIso_inv_appLE_section_eq, h_hom_mem, section_to_quotient_eval,
        iso_hom_inv_right]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [quotient_eval_eq_ring_hom, eval_ring_hom_on_variable, tale_chart_data.eq_algebraMap_X B.local_deriv_bound j, iso_inv_hom_left,
        teichmuller_hom_eq, coord_to_quotient_eval]
  have hom_top_iso : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.quotient_eval_ring_hom q)) = q := by
    intro q
    have h := RingHom.congr_fun mv_poly_bounded q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← hom_top_iso x, ← hom_top_iso y, hxy]
  · rw [h_quotient_eval, iso_hom_inv_right]

theorem pullback_implies_surjective (B : lifted_chart_data π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    Function.Surjective B.eval_ring_hom_scheme_presheaf_morphism := by
  intro y
  obtain ⟨q, hq⟩ := (pullback_implies_bijective B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩

theorem pullback_ker_equals_ideal_span (B : lifted_chart_data π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    RingHom.ker B.eval_ring_hom_scheme_presheaf_morphism = Ideal.span (Set.range B.ideal_generator_polynomial) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have h0 : B.quotient_eval_ring_hom (Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) a) = 0 := by
      rw [quotient_eval_eq_ring_hom]
      exact RingHom.mem_ker.mp ha
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range B.ideal_generator_polynomial)) a = 0 :=
      (pullback_implies_bijective B hU hB).1 (by rw [h0, map_zero])
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
  · intro a ha
    exact RingHom.mem_ker.mpr (B.eval_ring_hom_vanishes_on_ideal a ha)

theorem pullback_implies_bijective_v2 (B : lifted_chart_data π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    Function.Bijective B.quotient_eval_ring_hom :=
  pullback_implies_bijective B hU hB

end lifted_chart_data

end ideal_sheaf_smooth_resolution

end
