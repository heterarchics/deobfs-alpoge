import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.scheme_eval_ring_hom
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.split_variables_polynomial_iso
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.smooth_etale_factorization
import Background.scheme_structure_morphism
import Background.ideal_sheaf_jacobian_2
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem presheaf_map_compatibility {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ} (f : A ⟶ B)
    (g : B ⟶ C) (f' : A ⟶ D) (g' : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x) := by
  have h1 : (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map (f ≫ g)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x)
      = (Z.presheaf.map (f' ≫ g')).hom x := by
    rw [Functor.map_comp]; rfl
  have h3 : Z.presheaf.map (f ≫ g) = Z.presheaf.map (f' ≫ g') := by
    apply Scheme.presheaf_map_eq_of_opens_eq
  rw [h1, h2, h3]

private theorem top_iso_roundtrip {Z : Scheme.{u}} (V : Z.Opens) (x : Γ(Z, V)) :
    V.topIso.hom.hom (V.topIso.inv.hom x) = x :=
  V.topIso.commRingCatIsoToRingEquiv.right_inv x

private theorem top_iso_inv_equals_appLE {Z : Scheme.{u}} (V : Z.Opens) :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  simp
  apply Scheme.presheaf_map_eq_of_opens_eq

private theorem appLE_factorization (f : Y ⟶ X) {U W : X.Opens} {V : Y.Opens} (hWU : W ≤ U)
    (e : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hVU = X.presheaf.map (homOfLE hWU).op ≫ f.appLE W V e := by
  rw [Scheme.Hom.map_appLE]

private theorem etale_comp_ring_equiv {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (e : A ≃+* B) (hf : f.Etale) : (f.comp e.toRingHom).Etale :=
  RingHom.Etale.respectsIso.2 f e hf

private def fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_2 (m d : ℕ) :
    ULift.{u} (Fin (m + d)) ≃ ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

private theorem fin_sum_fin_equiv_inl_ideal_sheaf_smooth_resolution (m d : ℕ) (j : Fin m) :
    fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_2 m d (ULift.up (Fin.castAdd d j)) = Sum.inl (ULift.up j) := by
  simp [fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_2]

private theorem formally_etale_finite_presentation_implies_etale {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (h1 : @Algebra.FormallyEtale A B _ _ f.toAlgebra)
    (h2 : @Algebra.FinitePresentation A B _ _ f.toAlgebra) : f.Etale :=
  @Algebra.Etale.mk A B _ _ f.toAlgebra h1 h2

private theorem ideal_map_top_implies_top {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : ∀ x, g (f x) = x) (I : Ideal A) (hI : Ideal.map f I = ⊤) : I = ⊤ := by
  have h2 : Ideal.map g (Ideal.map f I) = I := by
    rw [Ideal.map_map]
    have hc : g.comp f = RingHom.id A := RingHom.ext hgf
    rw [hc, Ideal.map_id]
  rw [hI, Ideal.map_top] at h2
  exact h2.symm

private theorem ideal_sheaf_data_top_of_affine_open {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    ideal_sheaf_data_restrict D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_sheaf_data_restrict_eq_comap,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1,
    hD, Ideal.map_top]
  simp

private theorem ideal_sheaf_data_top_of_affine_open_converse {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : ideal_sheaf_data_restrict D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, ← ideal_sheaf_data_restrict_eq_comap, hD]
    simp
  rw [top_iso_inv_equals_appLE] at h1
  exact ideal_map_top_implies_top _ V.topIso.hom.hom (top_iso_roundtrip V) _ h1

private theorem smooth_composition_finite_type (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {V : Y.Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ(Y, V) _ _ (structure_morphism_algebra k (h ≫ p) V) :=
  @finite_type_affine_section k _ Y (h ≫ p) _ ⟨V, hV⟩ (structure_morphism_algebra k (h ≫ p) V)
    (algebra_map_eq_structure_morphism k (h ≫ p) V)

private theorem smooth_local_etale_presentation (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} (power_of_two_bound_approximation_framework : tale_chart_data p W m)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) {d : ℕ}
    (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme) (h_witt_in_filter : Etale g)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (m + d))) k →+* Γ(Y, V),
      ψ.Etale ∧ (∀ a : k, ψ (MvPolynomial.C a) = structure_morphism_ring_hom k (h ≫ p) V a) ∧
        ∀ j : Fin m, ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j)))
          = (h.appLE W V e).hom (power_of_two_bound_approximation_framework.mv_polynomial_var_image j) := by
  have := h_witt_in_filter
  let _ : Algebra k Γ(X, W) := structure_morphism_algebra k p W
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := power_of_two_bound_approximation_framework.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := power_of_two_bound_approximation_framework.chart_scalar_tower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    power_of_two_bound_approximation_framework.chart_algebra_formally_etale hW
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := algebra_from_affine_map hW g
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    etale_mv_polynomial_algebra_inst_finite hW hV g
  set χ : MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k →+* Γ(Y, V) :=
    (eval_ring_hom_from_affine_map hW g).comp
      (integral_closure_kahler_differential.aeval_sum_elim_algHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)).toRingHom
    with w_def_x
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) := χ.toAlgebra
  let _ := integral_closure_kahler_differential.sum_elim_algebra_instance k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
  have : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [integral_closure_kahler_differential.algebra_map_eq_aeval_sum_elim]
      rfl)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) :=
    integral_closure_kahler_differential.formally_etale_sum_comp k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
      Γ(Y, V)
  have h_ring_hom_char : ∀ a : k, χ (MvPolynomial.C a) = structure_morphism_ring_hom k (h ≫ p) V a := by
    intro a
    have hc := (integral_closure_kahler_differential.aeval_sum_elim_algHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W)).commutes a
    rw [MvPolynomial.algebraMap_eq] at hc
    have h1 : integral_closure_kahler_differential.aeval_sum_elim_algHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.C a) = MvPolynomial.C (structure_morphism_ring_hom k p W a) := by
      rw [hc, MvPolynomial.algebraMap_apply, algebra_map_eq_structure_morphism]
    rw [w_def_x]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, eval_hom_sends_C hW h e g hg, appLE_element_wise_compatibility]
  have x_eq_inverse_transpose : ∀ j : Fin m, χ (MvPolynomial.X (Sum.inl (ULift.up j)))
      = (h.appLE W V e).hom (power_of_two_bound_approximation_framework.mv_polynomial_var_image j) := by
    intro j
    have h1 : integral_closure_kahler_differential.aeval_sum_elim_algHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.X (Sum.inl (ULift.up j)))
        = MvPolynomial.C (integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin m)) Γ(X, W)
            (ULift.up j)) := by
      rw [← integral_closure_kahler_differential.algebra_map_eq_aeval_sum_elim]
      exact integral_closure_kahler_differential.algebra_map_X_inl_eq_C k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W) (ULift.up j)
    rw [w_def_x]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, power_of_two_bound_approximation_framework.chart_aeval_eq j, eval_hom_sends_C hW h e g hg]
  let _ : Algebra k Γ(Y, V) := structure_morphism_algebra k (h ≫ p) V
  have : Algebra.FiniteType k Γ(Y, V) := smooth_composition_finite_type p h hV
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [algebra_map_eq_structure_morphism, MvPolynomial.algebraMap_eq]
      exact (h_ring_hom_char a).symm)
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V)
  have : IsNoetherianRing (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) :=
    inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have chi_etale : χ.Etale := formally_etale_finite_presentation_implies_etale χ inferInstance inferInstance
  refine ⟨χ.comp (MvPolynomial.renameEquiv k (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_2 m d)).toRingEquiv.toRingHom,
    etale_comp_ring_equiv χ (MvPolynomial.renameEquiv k (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_2 m d)).toRingEquiv chi_etale,
    ?_, ?_⟩
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact h_ring_hom_char a
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [fin_sum_fin_equiv_inl_ideal_sheaf_smooth_resolution]
    exact x_eq_inverse_transpose j

private theorem smooth_local_chart_extension (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (y : Y) (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (d : ℕ) (c' : tale_chart_data (h ≫ p) V (m + d)) (hVU : V ≤ h ⁻¹ᵁ U),
      IsAffineOpen V ∧ y ∈ V ∧
      (∀ j : Fin m, c'.mv_polynomial_var_image (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.mv_polynomial_var_image j)) ∧
      (∀ D : X.IdealSheafData, ideal_sheaf_data_restrict D U = ⊤ → ideal_sheaf_data_restrict (D.comap h) V = ⊤) ∧
      (∀ (D : X.IdealSheafData) (S : Finset (Fin m)), ideal_sheaf_data_restrict D U = c.pullback_ideal S →
        ideal_sheaf_data_restrict (D.comap h) V = c'.pullback_ideal (S.map (Fin.castAddEmb d))) := by
  obtain ⟨W, V, d, e, hW, hV, hyV, hWU, -, g, h_witt_in_filter, alg_elem_in_bot_over_alg_closed⟩ :=
    coordinate_ring_property.smooth_etale_chart_within_both_opens h y U hy ⊤ (by trivial)
  obtain ⟨ψ, h_etale_presentation, h_fixes, h_embed_prop⟩ := smooth_local_etale_presentation p h hW (c.restrict_embedding_to_smaller_subalgebra hWU) hV e g h_witt_in_filter alg_elem_in_bot_over_alg_closed
  have hVU : V ≤ h ⁻¹ᵁ U := fun z hz => hWU (e hz)
  set v : ULift.{u} (Fin (m + d)) → Γ(V.toScheme, ⊤) :=
    fun i => V.topIso.inv.hom (ψ (MvPolynomial.X i)) with v_def_3
  have jacobian_nondegenerate : Etale (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v) :=
    etale_ring_hom_implies_etale_morphism (h ≫ p) hV ψ h_fixes h_etale_presentation
      (y := fun i => ψ (MvPolynomial.X i)) (hX := fun _ => rfl)
  have fin_m_prop : ∀ j : Fin m,
      (tale_chart_data.polynomial_eval_map (h ≫ p) V v jacobian_nondegenerate).mv_polynomial_var_image (Fin.castAdd d j)
        = ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j))) := by
    intro j
    rw [tale_chart_data.eq_algebraMap_X, tale_chart_data.tale_chart_of_affine_space_hom_map_eq,
      show (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (Fin.castAdd d j)))
          = v (ULift.up (Fin.castAdd d j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [v_def_3]
    exact top_iso_roundtrip V _
  refine ⟨V, d, tale_chart_data.polynomial_eval_map (h ≫ p) V v jacobian_nondegenerate, hVU, hV, hyV, ?_, ?_, ?_⟩
  · intro j
    refine (fin_m_prop j).trans ((h_embed_prop j).trans ?_)
    rw [tale_chart_data.restriction_compatible_with_sheaf_map c hWU j]
    have h5 := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, V) => φ.hom (c.mv_polynomial_var_image j))
      (appLE_factorization h hWU e hVU)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h5
    exact h5.symm
  · intro D hD
    have h1 : ideal_sheaf_data_restrict D W = ⊤ := section_top_restriction_top D hWU hD
    have h2 : D.ideal ⟨W, hW⟩ = ⊤ := ideal_sheaf_data_top_of_affine_open_converse hW D h1
    have h3 : (D.comap h).ideal ⟨V, hV⟩ = ⊤ := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_top]
    exact ideal_sheaf_data_top_of_affine_open hV (D.comap h) h3
  · intro D S hD
    have h1 : ideal_sheaf_data_restrict D W = (c.restrict_embedding_to_smaller_subalgebra hWU).pullback_ideal S :=
      section_restriction_compat hWU c D S hD
    have h2 : D.ideal ⟨W, hW⟩
        = Ideal.span ((c.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image '' (S : Set (Fin m))) :=
      tale_chart_data.ideal_sheaf_data_span (c.restrict_embedding_to_smaller_subalgebra hWU) hW D S h1
    apply ideal_sheaf_data_from_span hV
    rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_span]
    congr 1
    rw [Finset.coe_map, Set.image_image, Set.image_image]
    have q_exists : ∀ i : Fin m, (h.appLE W V e).hom ((c.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image i)
        = (tale_chart_data.polynomial_eval_map (h ≫ p) V v jacobian_nondegenerate).mv_polynomial_var_image (Fin.castAddEmb d i) := by
      intro i
      rw [Fin.castAddEmb_apply]
      exact ((fin_m_prop i).trans (h_embed_prop i)).symm
    exact Set.image_congr (fun i _ => q_exists i)

theorem smooth_local_chart_coordinate_compatibility (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (y : Y)
    (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (hVU : V ≤ h ⁻¹ᵁ U) (d : ℕ) (c' : tale_chart_data (h ≫ p) V (m + d)),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.mv_polynomial_var_image (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.mv_polynomial_var_image j) := by
  obtain ⟨V, d, c', hVU, hV, hyV, hypothesis_name, -, -⟩ := smooth_local_chart_extension p h c y hy
  exact ⟨V, hVU, d, c', hV, hyV, hypothesis_name⟩

theorem smooth_pullback_ideal_sheaf_data (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    ideal_sheaf_smooth_over_field (h ≫ p) (D.comap h) := by
  obtain ⟨i, hi, h_eisenstein_data⟩ := List.mem_iff_getElem.1 hD
  refine ideal_sheaf_data_property_from_local_condition (D.comap h) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := ((tale_covering_condition_iff p E).1 hE).2 (h.base y)
  obtain ⟨V, d, c', _, _, hyV, _, htop, homogenization_result⟩ := smooth_local_chart_extension p h c y hxU
  refine ⟨V, hyV, m + d, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_eisenstein_data] at h1
      exact htop D h1
  | some t =>
      right
      refine ⟨Fin.castAdd d t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_eisenstein_data] at h1
      have h2 := homogenization_result D {t} h1
      rw [Finset.map_singleton, Fin.castAddEmb_apply] at h2
      exact h2

private theorem smooth_pullback_chart_transfer (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (E : List X.IdealSheafData) {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (a : ℕ → Option (Fin m))
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → ideal_sheaf_data_restrict E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      ideal_sheaf_data_restrict E[i] U = c.pullback_ideal {t})
    {V : Y.Opens} {d : ℕ} (c' : tale_chart_data (h ≫ p) V (m + d))
    (htop : ∀ D : X.IdealSheafData, ideal_sheaf_data_restrict D U = ⊤ → ideal_sheaf_data_restrict (D.comap h) V = ⊤)
    (homogenization_result : ∀ (D : X.IdealSheafData) (S : Finset (Fin m)), ideal_sheaf_data_restrict D U = c.pullback_ideal S →
      ideal_sheaf_data_restrict (D.comap h) V = c'.pullback_ideal (S.map (Fin.castAddEmb d))) :
    (∀ i < (E.map (fun D => D.comap h)).length, ∀ j < (E.map (fun D => D.comap h)).length,
        ∀ t : Fin (m + d), Option.map (Fin.castAdd d) (a i) = some t →
          Option.map (Fin.castAdd d) (a j) = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length),
          Option.map (Fin.castAdd d) (a i) = none →
          ideal_sheaf_data_restrict (E.map (fun D => D.comap h))[i] V = ⊤) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length) (t : Fin (m + d)),
          Option.map (Fin.castAdd d) (a i) = some t →
          ideal_sheaf_data_restrict (E.map (fun D => D.comap h))[i] V = c'.pullback_ideal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    have hi' : i < E.length := by simpa using hi
    have hj' : j < E.length := by simpa using hj
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      cases haj : a j with
      | none => rw [haj] at h2; simp at h2
      | some t₂ =>
        rw [hai] at h1
        rw [haj] at h2
        have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
        have e2 : Fin.castAdd d t₂ = t := Option.some.inj h2
        have ht : t₁ = t₂ := (Fin.castAddEmb d).injective (by
          rw [Fin.castAddEmb_apply, Fin.castAddEmb_apply, e1, e2])
        exact hinj i hi' j hj' t₁ hai (by rw [haj, ht])
  · intro i hi hni
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => exact htop _ (hnone i hi' hai)
    | some _ => rw [hai] at hni; simp at hni
  · intro i hi t h1
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      rw [hai] at h1
      have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
      have h2 := homogenization_result _ {t₁} (hsome i hi' t₁ hai)
      rw [Finset.map_singleton, Fin.castAddEmb_apply, e1] at h2
      exact h2

theorem smooth_pullback_ideal_sheaf_list (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    tale_covering_condition (h ≫ p) (E.map (fun D => D.comap h)) := by
  rw [tale_covering_condition_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_eventually_2, rfl⟩ := hD
    exact smooth_pullback_ideal_sheaf_data p h E hE D₀ h_eventually_2
  · intro y
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := ((tale_covering_condition_iff p E).1 hE).2 (h.base y)
    obtain ⟨V, d, c', _, _, hyV, _, htop, homogenization_result⟩ := smooth_local_chart_extension p h c y hxU
    have hL := smooth_pullback_chart_transfer p h E c a hinj hnone hsome c' htop homogenization_result
    exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i),
      hL.1, hL.2.1, hL.2.2⟩

theorem smooth_pullback_singleton_ideal_sheaf (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (H : X.IdealSheafData) (hH : tale_covering_condition p [H]) :
    tale_covering_condition (h ≫ p) [H.comap h] := by
  have hcomp := smooth_pullback_ideal_sheaf_list p h [H] hH
  rw [List.map_cons, List.map_nil] at hcomp
  exact hcomp

private theorem comap_support_subset_ideal_sheaf_smooth_resolution_2 (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y)
    (hy : y ∈ (I.comap f).support) : f.base y ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
  exact hy

theorem smooth_pullback_membership_relation (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) :
    locally_generated_by_chart (h ≫ p) (Z.comap h) (E.map (fun D => D.comap h)) := by
  intro y hy
  have h_is_integral_17 : h.base y ∈ Z.support := comap_support_subset_ideal_sheaf_smooth_resolution_2 h Z y hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := morphism_evaluation_at_points (h.base y) h_is_integral_17
  obtain ⟨V, d, c', _, _, hyV, _, htop, homogenization_result⟩ := smooth_local_chart_extension p h c y hxU
  have hL := smooth_pullback_chart_transfer p h E c a hinj hnone hsome c' htop homogenization_result
  exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i), S.map (Fin.castAddEmb d),
    hL.1, hL.2.1, hL.2.2, homogenization_result Z S hZU⟩

end ideal_sheaf_smooth_resolution
