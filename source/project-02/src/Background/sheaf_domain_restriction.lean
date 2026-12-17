import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.scheme_presheaf_morphism
import Background.chart_restrict_ideal
import Background.toric_affine_patch_morphism
import Background.variable_ideal_rees_algebra
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def filter_indices_removing_element (m : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    Finset (Fin (m - ({a} : Finset (Fin m)).card)) :=
  Finset.filter (fun i => fin_compl_order_embedding m {a} i ∈ S) Finset.univ

theorem mem_filter_indices_iff_ideal_sheaf_smooth_resolution_3 (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    (i : Fin (m - ({a} : Finset (Fin m)).card)) :
    i ∈ filter_indices_removing_element m S a ↔ fin_compl_order_embedding m {a} i ∈ S := by
  simp [filter_indices_removing_element]

theorem mem_filter_indices_of_preimage_in_S (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    {s : Fin m} (hs : s ∈ S) {i : Fin (m - ({a} : Finset (Fin m)).card)}
    (hi : fin_compl_order_embedding m {a} i = s) : i ∈ filter_indices_removing_element m S a := by
  rw [mem_filter_indices_iff_ideal_sheaf_smooth_resolution_3, hi]
  exact hs

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem restriction_compatibility_ideal_sheaf_smooth_resolution (B : lifted_chart_data π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) :
    (B.local_deriv_bound.restrict_embedding_to_smaller_subalgebra hV).map ≫ affine_patch_morphism k m S s =
      π.resLE U V (hV.trans B.domain_le_preimage) ≫ c.map := by
  have key : X₁.homOfLE hV ≫ π.resLE U B.domain B.domain_le_preimage
      = π.resLE U V (hV.trans B.domain_le_preimage) := by
    apply (cancel_mono (Scheme.Opens.ι U)).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι]
  rw [tale_chart_data.tale_chart_restrict_map_eq, Category.assoc, B.comm, ← Category.assoc, key]

def lifted_chart_data.scaled_star_projection (B : lifted_chart_data π c S s) (V : X₁.Opens) (hV : V ≤ B.domain) :
    lifted_chart_data π c S s where
  domain := V
  domain_le_preimage := hV.trans B.domain_le_preimage
  local_deriv_bound := B.local_deriv_bound.restrict_embedding_to_smaller_subalgebra hV
  comm := restriction_compatibility_ideal_sheaf_smooth_resolution B V hV

@[simp] theorem lifted_chart_data.restrict_domain_domain_eq (B : lifted_chart_data π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.scaled_star_projection V hV).domain = V := rfl

theorem lifted_chart_data.restrict_domain_data_eq (B : lifted_chart_data π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.scaled_star_projection V hV).local_deriv_bound = B.local_deriv_bound.restrict_embedding_to_smaller_subalgebra hV := rfl

theorem lifted_chart_data.exists_affine_open_containing_point_ideal_sheaf_smooth_resolution_5 (B : lifted_chart_data π c S s) (x : X₁)
    (hx : x ∈ B.domain) :
    ∃ V : X₁.Opens, V ≤ B.domain ∧ IsAffineOpen V ∧ x ∈ V := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X₁.isBasis_affineOpens hx
  exact ⟨V, hVU, hV, hxV⟩

private theorem top_iso_inv_eq_appLE {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge = V.topIso.inv := by
  simp
  rfl

private theorem ideal_of_embedding_coords_eq_span {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} [IsAffine V.toScheme]
    (d : tale_chart_data p' V n) (T : Finset (Fin n)) :
    (d.pullback_ideal T).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.map V.topIso.inv.hom (Ideal.span (d.mv_polynomial_var_image '' (T : Set (Fin n)))) := by
  rw [tale_chart_data.pullback_ideal_eq, Scheme.IdealSheafData.comap_ideal_top_eq_ideal_map_appTop,
    coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, Scheme.IdealSheafData.ofIdealTop_ideal_top_eq_id, Ideal.map_span,
    Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem ideal_sheaf_comap_ideal_eq {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) [IsAffine V.toScheme] :
    (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩
      = Ideal.map V.topIso.inv.hom (J.ideal ⟨V, hV⟩) := by
  rw [← top_iso_inv_eq_appLE V]
  exact Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (Scheme.Opens.ι_preimage_self V).ge

private theorem embedding_coord_eq_top_iso_image {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (d : tale_chart_data p' V n)
    (j : Fin n) :
    (Scheme.Hom.appTop d.map).hom (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j))
      = V.topIso.inv.hom (d.mv_polynomial_var_image j) := by
  rw [tale_chart_data.eq_algebraMap_X]
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem appLE_top_eq_appTop_morphism {A B : Scheme.{u}} (f : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens)) :
    f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e = Scheme.Hom.appTop f := by
  have h1 : A.presheaf.map (homOfLE e).op = 𝟙 Γ(A, ⊤) := A.presheaf.map_id (op (⊤ : A.Opens))
  calc f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e
      = f.app (⊤ : B.Opens) ≫ A.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : B.Opens) ≫ 𝟙 Γ(A, ⊤) := by rw [h1]
    _ = Scheme.Hom.appTop f := Category.comp_id _

theorem comap_subscheme_ideal_eq_filter (c : tale_chart_data p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a}) :
    ideal_sheaf_data_restrict (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).pullback_ideal (filter_indices_removing_element m S a) := by
  classical
  have hW : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := subscheme_preimage_of_affine_open_is_affine_open H hU
  have : IsAffine (H.subschemeι ⁻¹ᵁ U).toScheme := hW
  have hmem : c.mv_polynomial_var_image a ∈ H.ideal ⟨U, hU⟩ := by
    rw [c.ideal_sheaf_data_span hU H {a} hH]
    exact Ideal.subset_span ⟨a, by simp, rfl⟩
  have hφa : (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image a) = 0 := by
    have happ := Scheme.IdealSheafData.subschemeι_app H ⟨U, hU⟩
    have complex_sign_to_zmod2 := congrArg (fun f => (CommRingCat.Hom.hom f) (c.mv_polynomial_var_image a)) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at complex_sign_to_zmod2
    rw [Scheme.Hom.appLE_eq_app, complex_sign_to_zmod2,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have h_deformation : Ideal.span
        ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.mv_polynomial_var_image '' (S : Set (Fin m))))
      = Ideal.span ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).mv_polynomial_var_image ''
          ((filter_indices_removing_element m S a : Finset (Fin (m - ({a} : Finset (Fin m)).card))) :
            Set (Fin (m - ({a} : Finset (Fin m)).card)))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      by_cases h_val_lt_one_3 : j = a
      · subst h_val_lt_one_3
        rw [hφa]
        exact Ideal.zero_mem _
      · have h_j_not_mem : j ∉ ({a} : Finset (Fin m)) := by simpa using h_val_lt_one_3
        obtain ⟨i, hi⟩ := fin_compl_order_embedding_surjective_onto_compl m ({a} : Finset        (Fin m)) h_j_not_mem
        have h_mem_subring : i ∈ filter_indices_removing_element m S a :=
          mem_filter_indices_of_preimage_in_S m S a (Finset.mem_coe.mp               hj) hi
        refine Ideal.subset_span ⟨i, Finset.mem_coe.mpr  h_mem_subring, ?_⟩
        rw [c.chart_restrict_vector_coord hU H {a} hH i,                     hi]
    · rw [Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      rw [c.chart_restrict_vector_coord hU H {a} hH i]
      exact Ideal.subset_span ⟨c.mv_polynomial_var_image (fin_compl_order_embedding m {a} i),
        ⟨fin_compl_order_embedding m {a} i, Finset.mem_coe.mpr ((mem_filter_indices_iff_ideal_sheaf_smooth_resolution_3 m S a i).mp
          (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩
  have h_ideal_vanishes : (ideal_sheaf_data_restrict (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩
      = ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).pullback_ideal (filter_indices_removing_element m S a)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩ := by
    rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_comap_ideal_eq (Z.comap H.subschemeι) hW,
      ideal_of_embedding_coords_eq_span,
      Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict Z H.subschemeι ⟨U, hU⟩
        ⟨H.subschemeι ⁻¹ᵁ U, hW⟩ le_rfl,
      c.ideal_sheaf_data_span hU Z S morphism_evaluation_at_points, Ideal.map_span, h_deformation]
  exact (Scheme.IdealSheafData.equivOfIsAffine
    (X := (H.subschemeι ⁻¹ᵁ U).toScheme)).injective h_ideal_vanishes

private theorem domain_preimage_le_open_subscheme (B : lifted_chart_data π c S s)
    (Z H : X.IdealSheafData)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain ≤ q ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) := by
  intro y hy
  have h2 : ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π).base y ∈ U := B.domain_le_preimage hy
  rw [← hq] at h2
  exact h2

private theorem map_composition_factorization (B : lifted_chart_data π c S s)
    (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (a : Fin m) (ha : a ∈ S) (map_6 : a ≠ s) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
        (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).map ≫
          affine_space_structure_morphism k (m - ({a} : Finset (Fin m)).card) =
      ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ (q ≫ (H.subschemeι ≫ p)) := by
  have h := (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
    (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).tale_chart_commute
  rw [h, ← Category.assoc (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι π p, ← hq, Category.assoc]

private theorem comm_square_for_restricted_covering (B : lifted_chart_data π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (a : Fin m) (ha : a ∈ S) (map_6 : a ≠ s) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : fin_compl_order_embedding m {a} s' = s)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
        (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).map ≫
          affine_patch_morphism k (m - ({a} : Finset (Fin m)).card) (filter_indices_removing_element m S a) s' =
      q.resLE (H.subschemeι ⁻¹ᵁ U) ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain)
          (domain_preimage_le_open_subscheme B Z H q hq) ≫
        (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).map := by
  classical
  have hle := domain_preimage_le_open_subscheme B Z H q hq
  have hr : q.resLE (H.subschemeι ⁻¹ᵁ U)
        ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle ≫ (H.subschemeι ⁻¹ᵁ U).ι
      = ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ q := by
    rw [Scheme.Hom.resLE_comp_ι]
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, tor_mult_is_iso,
      map_composition_factorization B hB Z H hs morphism_evaluation_at_points a ha map_6 hH q hq,
      (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).tale_chart_commute]
    simp only [← Category.assoc]
    rw [hr]
  · rintro ⟨i₀⟩
    have hL : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
            (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
              (((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.appLE B.domain
                ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
                (B.local_deriv_bound.mv_polynomial_var_image (fin_compl_order_embedding m {a} j))) := by
      intro j
      rw [embedding_coord_eq_top_iso_image, tale_chart_data.chart_restrict_vector_coord]
    have hM : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = (H.subschemeι ⁻¹ᵁ U).topIso.inv.hom
              ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
                (c.mv_polynomial_var_image (fin_compl_order_embedding m {a} j))) := by
      intro j
      rw [embedding_coord_eq_top_iso_image, tale_chart_data.chart_restrict_vector_coord]
    have v_le_bound_expr : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl
          ≫ q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle
        = π.appLE U B.domain B.domain_le_preimage
          ≫ (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.appLE B.domain
              ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE q H.subschemeι U (H.subschemeι ⁻¹ᵁ U)
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl hle,
        Scheme.Hom.appLE_comp_appLE (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι π U B.domain
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) B.domain_le_preimage le_rfl]
      exact Scheme.Hom.appLE_congr_of_eq_morphism_3 hq _ _ _ _
    have h_section_property : ∀ x : Γ(X, U),
        (q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
        = ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.appLE B.domain
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
          ((π.appLE U B.domain B.domain_le_preimage).hom x) := by
      intro x
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) x) v_le_bound_expr
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have e2 : (⊤ : ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).toScheme.Opens)
        ≤ (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
            ⁻¹ᵁ (⊤ : (H.subschemeι ⁻¹ᵁ U).toScheme.Opens) := by simp
    have hres : (H.subschemeι ⁻¹ᵁ U).topIso.inv ≫
          Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
        = q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle
          ≫ ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv := by
      rw [← top_iso_inv_eq_appLE (H.subschemeι ⁻¹ᵁ U),
        ← appLE_top_eq_appTop_morphism (q.resLE (H.subschemeι ⁻¹ᵁ U)
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle) e2,
        Scheme.Hom.appLE_comp_appLE (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
          (H.subschemeι ⁻¹ᵁ U).ι (H.subschemeι ⁻¹ᵁ U) ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).ge e2,
        ← top_iso_inv_eq_appLE
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain),
        Scheme.Hom.appLE_comp_appLE
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).ι q (H.subschemeι ⁻¹ᵁ U)
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) ⊤ hle
          (Scheme.Opens.ι_preimage_self _).ge]
      exact Scheme.Hom.appLE_congr_of_eq_morphism_3 hr _ _ _ _
    have h_nonzero_points_sum : ∀ y : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U),
        (Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle)).hom
          ((H.subschemeι ⁻¹ᵁ U).topIso.inv.hom y)
        = ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
            ((q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom y) := by
      intro y
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) y) hres
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have h_nilpotent_3 : (fin_compl_order_embedding m {a} i₀ ∈ S ∧ fin_compl_order_embedding m {a} i₀ ≠ s)
        ↔ (i₀ ∈ filter_indices_removing_element m S a ∧ i₀ ≠ s') := by
      rw [mem_filter_indices_iff_ideal_sheaf_smooth_resolution_3]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 (by rw [hh, hs'])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 ((fin_compl_order_embedding m {a}).injective (by rw [hh, hs']))⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [tor_mult_coord_action, hM i₀, h_nonzero_points_sum, h_section_property,
      lifted_chart_data.eval_pi_map_case_split B (fin_compl_order_embedding m {a} i₀)]
    by_cases hP : fin_compl_order_embedding m {a} i₀ ∈ S ∧ fin_compl_order_embedding m {a} i₀ ≠ s
    · rw [if_pos hP, if_pos (h_nilpotent_3.mp hP)]
      simp only [map_mul]
      rw [hL i₀, hL s', hs']
    · rw [if_neg hP, if_neg (fun hh => hP (h_nilpotent_3.mpr hh))]
      exact hL i₀

def lifted_chart_data.restrict_covering_along_morphism (B : lifted_chart_data π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (a : Fin m) (ha : a ∈ S) (map_6 : a ≠ s) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : fin_compl_order_embedding m {a} s' = s)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    lifted_chart_data q (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH) (filter_indices_removing_element m S a) s' where
  domain := (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain
  domain_le_preimage := domain_preimage_le_open_subscheme B Z H q hq
  local_deriv_bound :=
    { map := (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
        (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).map
      tale_chart_commute :=
        map_composition_factorization B hB Z H hs morphism_evaluation_at_points a ha map_6 hH q hq
      etale_map := (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
        (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).etale_map }
  comm :=
    comm_square_for_restricted_covering B hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s' hs' q hq

@[simp] theorem lifted_chart_data.restrict_covering_domain_eq (B : lifted_chart_data π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (a : Fin m) (ha : a ∈ S) (map_6 : a ≠ s) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : fin_compl_order_embedding m {a} s' = s)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s' hs' q hq).domain =
      (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain := rfl

theorem lifted_chart_data.restrict_covering_map_eq (B : lifted_chart_data π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (a : Fin m) (ha : a ∈ S) (map_6 : a ≠ s) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : fin_compl_order_embedding m {a} s' = s)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s' hs' q hq).local_deriv_bound.map =
      (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a}
        (B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH)).map := rfl

theorem lifted_chart_data.singleton_covering_domain_is_bot (B : lifted_chart_data π c S s)
    (Z H : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {s}) :
    (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain = ⊥ := by
  have htop : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain = ⊤ :=
    B.ideal_sheaf_map_domain_eq_top Z H hs morphism_evaluation_at_points hH
  rw [eq_bot_iff]
  intro y hy
  have hxB : (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base y ∈ B.domain := hy
  have in_ideal_support : (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base y ∈ (ideal_sheaf_data_ker_of_morphism π Z H).support := by
    have hr : (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base y ∈
        Set.range (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base := Set.mem_range_self y
    rwa [Scheme.IdealSheafData.range_subschemeι] at hr
  have h1 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((ideal_sheaf_data_ker_of_morphism π Z H).comap B.domain.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact in_ideal_support
  rw [← ideal_sheaf_data_restrict_eq_comap, htop, Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((⊥ : TopologicalSpace.Closeds ↥B.domain) : Set ↥B.domain) :=
    h1
  simp at h2

end ideal_sheaf_smooth_resolution

end
