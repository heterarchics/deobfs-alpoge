import Mathlib
import Background.locally_principal_ideal_sheaf
import Background.flat_ideal_sheaf_pullback
import Background.vanishing_ideal_schemes
import Background.toric_affine_patch_morphism
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u

structure lifted_chart_data {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) (s : Fin m) where
  domain : X₁.Opens
  domain_le_preimage : domain ≤ π ⁻¹ᵁ U
  local_deriv_bound : tale_chart_data (π ≫ p) domain m
  comm : local_deriv_bound.map ≫ affine_patch_morphism k m S s = π.resLE U domain domain_le_preimage ≫ c.map

private theorem exists_pullback_open_cover {X₁ M : Scheme.{u}} (V : X₁.Opens)
    (q : V.toScheme ⟶ M) (W : M.Opens) :
    ∃ (dom : X₁.Opens) (h_dom_le_v : dom ≤ V) (g : dom.toScheme ⟶ W.toScheme)
      (r : dom.toScheme ⟶ V.toScheme),
      IsPullback g r W.ι q ∧ r ≫ V.ι = dom.ι ∧
        ∀ y, q.base y ∈ W → V.ι.base y ∈ dom := by
  classical
  have h_moller_cond : Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι) ≤ V := by
    rintro x ⟨y, rfl⟩
    have h1 : V.ι.base ((q ⁻¹ᵁ W).ι.base y) ∈ Set.range V.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h1
    exact h1
  obtain ⟨e, he⟩ : ∃ e : (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).toScheme ≅
      (q ⁻¹ᵁ W).toScheme,
      e.hom ≫ ((q ⁻¹ᵁ W).ι ≫ V.ι) = (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι :=
    ⟨IsOpenImmersion.isoOfRangeEq (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι
        ((q ⁻¹ᵁ W).ι ≫ V.ι) (Scheme.Opens.range_ι _),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  refine ⟨Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι), h_moller_cond, e.hom ≫ (q ∣_ W),
    e.hom ≫ (q ⁻¹ᵁ W).ι, ?_, ?_, ?_⟩
  · have h1 : IsPullback e.hom (e.hom ≫ (q ⁻¹ᵁ W).ι) ((q ⁻¹ᵁ W).ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 := h1.paste_horiz (isPullback_morphismRestrict q W)
    rwa [Category.id_comp] at h2
  · rw [Category.assoc]
    exact he
  · intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩

private theorem exists_family_of_lifted_charts {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) (Z : X.IdealSheafData)
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    ∃ F : ∀ s : Fin m, s ∈ S → lifted_chart_data π c S s,
      (∀ (s : Fin m) (hs : s ∈ S),
          IsPullback (F s hs).local_deriv_bound.map
            (π.resLE U (F s hs).domain (F s hs).domain_le_preimage)
            (affine_patch_morphism k m S s) c.map) ∧
      (∀ x : ↥X₁, x ∈ π ⁻¹ᵁ U → ∃ (s : Fin m) (hs : s ∈ S), x ∈ (F s hs).domain) := by
  classical
  have : AlgebraicGeometry.Etale c.map := c.etale_map
  have : AlgebraicGeometry.Flat c.map := inferInstance
  have hcomap : Z.comap U.ι = (coordinate_ideal_sheaf_data k m S).comap c.map := by
    rw [← ideal_sheaf_data_restrict_eq_comap, morphism_evaluation_at_points, tale_chart_data.pullback_ideal_eq]
  have hres : normalized_blowup (π ∣_ U) ((coordinate_ideal_sheaf_data k m S).comap c.map) := by
    have h1 := hπ.restrict_embedding_to_smaller_subalgebra U
    rwa [hcomap] at h1
  obtain ⟨q, -, hq⟩ := (vanishing_scheme_closed_immersion k m S).flat_pullback_factorization c.map hres
  have key : ∀ (s : Fin m) (hs : s ∈ S), ∃ B : lifted_chart_data π c S s,
      IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map ∧
        ∀ y, q.base y ∈ Scheme.Hom.opensRange (away_scheme_map k m S s hs) →
          (π ⁻¹ᵁ U).ι.base y ∈ B.domain := by
    intro s hs
    obtain ⟨dom, hle, g, r, hpb, h_mul_le_left_2, hmem⟩ :=
      exists_pullback_open_cover (π ⁻¹ᵁ U) q (Scheme.Hom.opensRange (away_scheme_map k m S s hs))
    have hrange : Set.range (Scheme.Hom.opensRange (away_scheme_map k m S s hs)).ι.base
        = Set.range (away_scheme_map k m S s hs).base :=
      Scheme.Opens.range_ι (Scheme.Hom.opensRange (away_scheme_map k m S s hs))
    obtain ⟨h_finset_exists, euler_eval_in_span⟩ : ∃ e : (Scheme.Hom.opensRange (away_scheme_map k m S s hs)).toScheme ≅
        affine_space_scheme k m,
        e.hom ≫ affine_patch_morphism k m S s =
          (Scheme.Hom.opensRange (away_scheme_map k m S s hs)).ι ≫ vanishing_scheme_to_affine_space k m S := by
      refine ⟨IsOpenImmersion.isoOfRangeEq
          (Scheme.Hom.opensRange (away_scheme_map k m S s hs)).ι
          (away_scheme_map k m S s hs) hrange ≪≫ local_resolution_iso k m S s hs, ?_⟩
      have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
        (Scheme.Hom.opensRange (away_scheme_map k m S s hs)).ι
        (away_scheme_map k m S s hs) hrange
      rw [Iso.trans_hom, Category.assoc, ← away_map_factors_through_iso,
        ← Category.assoc, hfac]
    have inv_comp_away : h_finset_exists.inv ≫ (Scheme.Hom.opensRange (away_scheme_map k m S s hs)).ι ≫
        vanishing_scheme_to_affine_space k m S = affine_patch_morphism k m S s := by
      rw [← euler_eval_in_span, Iso.inv_hom_id_assoc]
    have hleft : r ≫ (π ∣_ U) = π.resLE U dom hle := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, h_mul_le_left_2]
    have hsq : IsPullback (g ≫ h_finset_exists.hom) (π.resLE U dom hle) (affine_patch_morphism k m S s) c.map := by
      have h1 : IsPullback (g ≫ h_finset_exists.hom) (𝟙 _) h_finset_exists.inv g :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have h2 := h1.paste_vert (hpb.paste_vert hq)
      rwa [Category.id_comp, hleft, inv_comp_away] at h2
    have h_jacobian_val_bounds : AlgebraicGeometry.Etale (g ≫ h_finset_exists.hom) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip c.etale_map
    refine ⟨⟨dom, hle, ⟨g ≫ h_finset_exists.hom, ?_, h_jacobian_val_bounds⟩, hsq.w⟩, hsq, hmem⟩
    calc (g ≫ h_finset_exists.hom) ≫ affine_space_structure_morphism k m
        = (g ≫ h_finset_exists.hom) ≫ affine_patch_morphism k m S s ≫ affine_space_structure_morphism k m := by
          rw [tor_mult_is_iso]
      _ = ((g ≫ h_finset_exists.hom) ≫ affine_patch_morphism k m S s) ≫ affine_space_structure_morphism k m := by
          simp only [Category.assoc]
      _ = (π.resLE U dom hle ≫ c.map) ≫ affine_space_structure_morphism k m := by rw [hsq.w]
      _ = π.resLE U dom hle ≫ c.map ≫ affine_space_structure_morphism k m := by simp only [Category.assoc]
      _ = π.resLE U dom hle ≫ U.ι ≫ p := by rw [c.tale_chart_commute]
      _ = (π.resLE U dom hle ≫ U.ι) ≫ p := by simp only [Category.assoc]
      _ = (dom.ι ≫ π) ≫ p := by rw [Scheme.Hom.resLE_comp_ι]
      _ = dom.ι ≫ π ≫ p := by simp only [Category.assoc]
  choose F spectrum_map_composition_2 zmod_two_2 using key
  refine ⟨F, spectrum_map_composition_2, ?_⟩
  intro x hx
  have hx' : x ∈ Set.range (π ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have hy : q.base y ∈
      (⨆ i : ↥S, Scheme.Hom.opensRange (away_scheme_map k m S i.1 i.2)) := by
    rw [away_opens_cover k m S]
    simp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.1, i.2, zmod_two_2 i.1 i.2 y hi⟩

def choose_lifted_chart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (s : Fin m) (hs : s ∈ S) : lifted_chart_data π c S s :=
  (exists_family_of_lifted_charts π c S Z hπ morphism_evaluation_at_points).choose s hs

theorem chosen_lifted_chart_is_pullback {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).local_deriv_bound.map
      (π.resLE U (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain
        (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain_le_preimage)
      (affine_patch_morphism k m S s) c.map :=
  (exists_family_of_lifted_charts π c S Z hπ morphism_evaluation_at_points).choose_spec.1 s hs

theorem chosen_lifted_charts_cover {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : tale_chart_data p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : normalized_blowup π Z) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ U) :
    ∃ (s : Fin m) (hs : s ∈ S), x ∈ (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain :=
  (exists_family_of_lifted_charts π c S Z hπ morphism_evaluation_at_points).choose_spec.2 x hx

theorem lifted_chart_data.lifted_chart_domain_is_affine {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : lifted_chart_data π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    IsAffine B.domain.toScheme := by
  have : IsAffine (affine_space_scheme k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).hom
  exact AlgebraicGeometry.IsAffine.of_isPullback hB

theorem lifted_chart_data.lifted_chart_is_pushout {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : lifted_chart_data π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.local_deriv_bound.map (π.resLE U B.domain B.domain_le_preimage) (affine_patch_morphism k m S s) c.map) :
    IsPushout (Scheme.Hom.appTop (affine_patch_morphism k m S s)) (Scheme.Hom.appTop c.map)
      (Scheme.Hom.appTop B.local_deriv_bound.map)
      (Scheme.Hom.appTop (π.resLE U B.domain B.domain_le_preimage)) := by
  have : IsAffine (affine_space_scheme k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (affine_space_spec_iso_ideal_sheaf_smooth_resolution_2 k m).hom
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback hB

end ideal_sheaf_smooth_resolution

end
