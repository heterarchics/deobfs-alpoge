import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_filtration_pullback
import Background.scheme_stratum_pullback
import Background.closed_immersion_towers
import Background.irreducible_components_topology
import Background.ideal_sheaf_pullback_5
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_comap_map
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace tower_morphism_structure

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  {S S' : nash_blowing_up_data k Y indexed_family_pullback_along_sigma}

private theorem irreducible_component_homeomorphism_preservation {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have h_irreducible_image : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have irred_preserved : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have h_zero_locus_prop : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro valuation_compat_3
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := valuation_compat_3
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨h_irreducible_image C hC.1, ?_⟩
    intro t ht hsub
    have h_support_subset_2 : f '' C ⊆ t := hsub
    have h_c_le_t : C ⊆ g '' t := fun x hx => ⟨f x, h_support_subset_2 ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (irred_preserved t ht) h_c_le_t
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro valuation_compat_3
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := valuation_compat_3
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := irred_preserved _ hC.1
      rwa [h_zero_locus_prop] at h1
    · intro t ht hsub
      have h_support_subset_2 : C ⊆ t := hsub
      have h_image_subset_4 : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, h_support_subset_2 hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (h_irreducible_image t ht) h_image_subset_4
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have h_x_eq : x' = x := hinj hxx
      rwa [← h_x_eq]

theorem irreducible_component_equiv_preservation (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length)
    (C : Set ↥(S.tower_subscheme i)) :
    C ∈ S.good_irreducible_components_nash_blowing_up_tower i ↔
      ⇑((P.stage_iso i hi.le).hom) '' C ∈ S'.good_irreducible_components_nash_blowing_up_tower i := by
  have hgf : ∀ x : ↥(S.tower_subscheme i),
      ((P.stage_iso i hi.le).inv).base (((P.stage_iso i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.stage_iso i hi.le) x
  have hfg : ∀ y : ↥(S'.tower_subscheme i),
      ((P.stage_iso i hi.le).hom).base (((P.stage_iso i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.stage_iso i hi.le) y
  have hcomm : ∀ x : ↥(S.tower_subscheme i),
      (S'.tower_subscheme_inclusion i).base (((P.stage_iso i hi.le).hom).base x)
        = (P.scaled_period_map i hi.le).base ((S.tower_subscheme_inclusion i).base x) := fun x =>
    congrArg (fun g : S.tower_subscheme i ⟶ S'.step_three i => g.base x)
      (P.stage_iso_commutes i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.scaled_period_map i hi.le)).injective
  have hsupp := P.support_image_under_morphism i hi
  simp only [nash_blowing_up_data.good_irreducible_components_iff_nash_blowing_up_tower]
  refine and_congr (irreducible_component_homeomorphism_preservation (⇑((P.stage_iso i hi.le).hom))
    (⇑((P.stage_iso i hi.le).inv)) (P.stage_iso i hi.le).hom.base.hom.continuous
    (P.stage_iso i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.tower_subscheme_inclusion i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.tower_subscheme_inclusion i).base (((P.stage_iso i hi.le).hom).base x)
        ∈ ((S'.center_ideal_data i).support : Set ↥(S'.step_three i)) :=
      h ⟨((P.stage_iso i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, h_eval_eq_20⟩ := hmem
    have teich_base_w : (P.scaled_period_map i hi.le).base w
        = (P.scaled_period_map i hi.le).base ((S.tower_subscheme_inclusion i).base x) := h_eval_eq_20.trans (hcomm x)
    have hwx : w = (S.tower_subscheme_inclusion i).base x := hinj teich_base_w
    rwa [hwx] at hw

private theorem surj_image_union_commutes {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, h_c_exists_2⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, h_c_exists_2, rfl⟩⟩

theorem stratification_component_image (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    S'.union_of_family i = ⇑((P.stage_iso i hi.le).hom) '' S.union_of_family i := by
  have hsurj : Function.Surjective ⇑((P.stage_iso i hi.le).hom) :=
    (Scheme.homeoOfIso (P.stage_iso i hi.le)).surjective
  rw [S'.union_of_family_eq i, S.union_of_family_eq i]
  exact surj_image_union_commutes _ hsurj _ _
    (fun C => P.irreducible_component_equiv_preservation i hi C)

private theorem iso_image_eq_preimage_inv {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem affine_cover_preimage_inv (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    S'.union_of_family i = ⇑((P.stage_iso i hi.le).inv) ⁻¹' S.union_of_family i :=
  (P.stratification_component_image i hi).trans
    (iso_image_eq_preimage_inv (P.stage_iso i hi.le) (S.union_of_family i))

theorem affine_cover_preimage_hom (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    ⇑((P.stage_iso i hi.le).hom) ⁻¹' S'.union_of_family i = S.union_of_family i := by
  rw [P.stratification_component_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.stage_iso i hi.le)).injective

theorem affine_cover_image_eq (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    (↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i)) =
      ⇑((P.stage_iso i hi.le).hom) '' (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)) := by
  have h1 : (↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i)) = closure (S'.union_of_family i) := rfl
  have h2 : (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)) = closure (S.union_of_family i) := rfl
  rw [h1, h2, P.stratification_component_image i hi]
  exact ((Scheme.homeoOfIso (P.stage_iso i hi.le)).image_closure (S.union_of_family i)).symm

theorem affine_cover_preimage_image (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    ⇑((P.stage_iso i hi.le).hom) ⁻¹' (↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i)) =
      (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)) := by
  rw [P.affine_cover_image_eq i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.stage_iso i hi.le)).injective

theorem structure_sheaf_comap_reduced (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.edge_length) :
    (S'.vanishing_ideal_data i).comap (P.stage_iso i hi.le).hom = S.vanishing_ideal_data i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.tower_subscheme i) :=
    S'.noetherian_space_from_structure i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) :=
    S.noetherian_space_from_structure i (P.stage_index_bound hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.tower_subscheme i) :=
    S'.reduced_stratum_of_reindex i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
    S.reduced_stratum_of_reindex i (P.stage_index_bound hi.le)
  have hfl : AlgebraicGeometry.Flat (P.stage_iso i hi.le).hom := inferInstance
  have hS : S'.good_irreducible_components_nash_blowing_up_tower i ⊆ irreducibleComponents ↥(S'.tower_subscheme i) :=
    fun C hC => ((S'.good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC).1
  have morphism_evaluation_at_points : (↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i)) = ⋃₀ (S'.good_irreducible_components_nash_blowing_up_tower i) :=
    (S'.closure_equals_union i).trans (S'.union_of_family_eq i)
  have hZ' : (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)) =
      ⇑((P.stage_iso i hi.le).hom).base ⁻¹' (⋃₀ (S'.good_irreducible_components_nash_blowing_up_tower i)) := by
    rw [← morphism_evaluation_at_points]
    exact (P.affine_cover_preimage_image i hi).symm
  rw [S'.vanishing_ideal_eq i, S.vanishing_ideal_eq i]
  exact vanishing_ideal_comap_under_flat_morphism (P.stage_iso i hi.le).hom hS morphism_evaluation_at_points hZ'

private theorem ideal_sheaf_subscheme_iso {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem affine_cover_subscheme_iso_exists (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.edge_length) :
    ∃ e : S.vanishing_subscheme_nash_blowing_up_tower i ≅ S'.vanishing_subscheme_nash_blowing_up_tower i,
      e.hom ≫ S'.vanishing_subscheme_inclusion_nash_blowing_up_tower i = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (P.stage_iso i hi.le).hom := by
  exact ideal_sheaf_subscheme_iso (P.stage_iso i hi.le) (S.vanishing_ideal_data i)
    (S'.vanishing_ideal_data i) (P.structure_sheaf_comap_reduced i hi)

def affine_cover_subscheme_iso (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.edge_length) : S.vanishing_subscheme_nash_blowing_up_tower i ≅ S'.vanishing_subscheme_nash_blowing_up_tower i :=
  (P.affine_cover_subscheme_iso_exists i hi).choose

@[reassoc]
theorem affine_cover_subscheme_iso_commutes (P : tower_morphism_structure S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.edge_length) :
    (P.affine_cover_subscheme_iso i hi).hom ≫ S'.vanishing_subscheme_inclusion_nash_blowing_up_tower i = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (P.stage_iso i hi.le).hom :=
  (P.affine_cover_subscheme_iso_exists i hi).choose_spec

theorem vanishing_locus_preimage_stratification_coproduct_isomorphism (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    (P.stage_iso i hi.le).hom ⁻¹ᵁ (S'.complement_open_set i) = S.complement_open_set i := by
  have h : ⇑((P.stage_iso i hi.le).hom) ⁻¹' (↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i)) =
      (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)) := P.affine_cover_preimage_image i hi
  have h2 : ⇑((P.stage_iso i hi.le).hom) ⁻¹'
      ((↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i))ᶜ) =
      ((↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem vanishing_locus_image (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    (↑(S'.complement_open_set i) : Set ↥(S'.tower_subscheme i)) =
      ⇑((P.stage_iso i hi.le).hom) '' (↑(S.complement_open_set i) : Set ↥(S.tower_subscheme i)) := by
  have key : (↑(S'.closure_as_closed_set i) : Set ↥(S'.tower_subscheme i)) =
      ⇑((P.stage_iso i hi.le).inv) ⁻¹' (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)) :=
    (P.affine_cover_image_eq i hi).trans
      (iso_image_eq_preimage_inv (P.stage_iso i hi.le)
        (↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i)))
  rw [S'.complement_open_eq i, S.complement_open_eq i, key,
    iso_image_eq_preimage_inv (P.stage_iso i hi.le)
      ((↑(S.closure_as_closed_set i) : Set ↥(S.tower_subscheme i))ᶜ),
    Set.preimage_compl]

theorem closed_sheaf_comap (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    (S'.ideal_sheaf_comap i).comap (P.stage_iso i hi.le).hom = S.ideal_sheaf_comap i := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : S'.center_ideal_data i = (S.center_ideal_data i).map (P.scaled_period_map i hi.le) := by
    rw [P.field_name i hi, map_equals_pushforward_ideal]
  simp only [nash_blowing_up_data.comap_ideal_sheaf_data_eq]
  rw [← Scheme.IdealSheafData.comap_comp, P.stage_iso_commutes i hi.le,
    Scheme.IdealSheafData.comap_comp, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ideal_sheaf_data_map_comap_eq]

private theorem open_subscheme_iso_exists {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have h_remaining_cond : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have h_set_membership : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact h_remaining_cond _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine h_set_membership _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem opens_sheaf_comap (P : tower_morphism_structure S S') (i : ℕ) (hi : i < S'.edge_length) :
    (S'.kernel_ideal_sheaf i).comap (P.stage_iso i hi.le).hom = S.kernel_ideal_sheaf i := by
  have h_n_le_s : TopologicalSpace.NoetherianSpace ↥(S'.tower_subscheme i) :=
    S'.noetherian_space_from_structure i hi.le
  have nonnegativity_bound : TopologicalSpace.NoetherianSpace ↥((S'.complement_open_set i).toScheme) :=
    noetherian_open_subscheme (S'.tower_subscheme i) (S'.complement_open_set i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.complement_open_set i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.stage_iso i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, h_compact_support_2⟩ := open_subscheme_iso_exists (P.stage_iso i hi.le) (S.complement_open_set i)
    (S'.complement_open_set i) (P.vanishing_locus_preimage_stratification_coproduct_isomorphism i hi)
  have := hψ
  have H : IsPullback ψ (S.complement_open_set i).ι (S'.complement_open_set i).ι (P.stage_iso i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨h_compact_support_2⟩
  have key := ideal_map_comap_pullback_square H
    ((S'.ideal_sheaf_comap i).comap (S'.complement_open_set i).ι)
  have hW : ((S'.ideal_sheaf_comap i).comap (S'.complement_open_set i).ι).comap ψ
      = (S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, h_compact_support_2, Scheme.IdealSheafData.comap_comp,
      P.closed_sheaf_comap i hi]
  rw [hW] at key
  have hS' : S'.kernel_ideal_sheaf i
      = ((S'.ideal_sheaf_comap i).comap (S'.complement_open_set i).ι).map (S'.complement_open_set i).ι :=
    (S'.kernel_ideal_sheaf_eq i).trans (map_eq_ker_compose _ _).symm
  have hS : S.kernel_ideal_sheaf i
      = ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).map (S.complement_open_set i).ι :=
    (S.kernel_ideal_sheaf_eq i).trans (map_eq_ker_compose _ _).symm
  rw [hS', hS]
  exact key

end tower_morphism_structure

end ideal_sheaf_smooth_resolution

end
