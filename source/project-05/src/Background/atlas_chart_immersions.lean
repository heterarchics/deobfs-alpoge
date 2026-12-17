import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.complement_support_schemes
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.scheme_open_cover_reduced
import Background.noetherian_affine_morphisms
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace divisor_cover_construction

namespace finite_open_cover_data

variable {T : torsion_data.{u}}

abbrev chart_scheme (D : finite_open_cover_data T) (i : D.idx) : Scheme.{u} := (D.open_cover_sets i).toScheme

abbrev chart_inclusion (D : finite_open_cover_data T) (i : D.idx) : D.chart_scheme i ⟶ D.divisor_total_space :=
  Sigma.ι (fun j : D.idx => (D.open_cover_sets j).toScheme) i

theorem atlas_chart_is_open_immersion (D : finite_open_cover_data T) (i : D.idx) :
    IsOpenImmersion (D.chart_inclusion i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.open_cover_sets j).toScheme) i)
  infer_instance

instance atlas_chart_is_open_immersion_instance (D : finite_open_cover_data T) (i : D.idx) :
    IsOpenImmersion (D.chart_inclusion i) :=
  atlas_chart_is_open_immersion D i

theorem atlas_chart_is_closed_immersion (D : finite_open_cover_data T) (i : D.idx) :
    IsClosedImmersion (D.chart_inclusion i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.open_cover_sets j).toScheme) i)
  infer_instance

instance atlas_chart_is_closed_immersion_instance (D : finite_open_cover_data T) (i : D.idx) :
    IsClosedImmersion (D.chart_inclusion i) :=
  atlas_chart_is_closed_immersion D i

theorem atlas_chart_quasi_compact (D : finite_open_cover_data T) (i : D.idx) :
    QuasiCompact (D.chart_inclusion i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.open_cover_sets j).toScheme) i)
  infer_instance

instance atlas_chart_quasi_compact_instance (D : finite_open_cover_data T) (i : D.idx) :
    QuasiCompact (D.chart_inclusion i) :=
  atlas_chart_quasi_compact D i

theorem atlas_chart_composite_factors_through_subscheme (D : finite_open_cover_data T) (i : D.idx) :
    D.chart_inclusion i ≫ D.divisor_structure_morphism = (D.open_cover_sets i).ι := by
  exact sigma_composes_with_union_morphism T.scheme D.open_cover_sets i

theorem atlas_chart_composite_factors_through_subscheme_ext (D : finite_open_cover_data T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.chart_inclusion i ≫ D.divisor_structure_morphism ≫ h = (D.open_cover_sets i).ι ≫ h := by
  exact sigma_comp_cover_morphism_eq_comp T.scheme D.open_cover_sets i h

theorem atlas_chart_base_image_in_subscheme (D : finite_open_cover_data T) (i : D.idx) (y : D.chart_scheme i) :
    D.divisor_structure_morphism.base ((D.chart_inclusion i).base y) ∈ D.open_cover_sets i := by
  have hmem : D.divisor_structure_morphism.base ((D.chart_inclusion i).base y) ∈ Set.range (D.open_cover_sets i).ι.base := by
    rw [← atlas_chart_composite_factors_through_subscheme D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem atlas_ideal_sheaf_comap_eq (D : finite_open_cover_data T) (i : D.idx) :
    (pushforward_ideal (D.chart_inclusion i) (D.span_of_evaluated_polys i)).comap (D.chart_inclusion i) = D.span_of_evaluated_polys i :=
  ideal_sheaf_smooth_resolution.ker_comap_subscheme_open_immersion (D.span_of_evaluated_polys i) (D.chart_inclusion i)

private theorem ideal_sheaf_of_quasi_compact_eq_ker {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : pushforward_ideal f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem presheaf_on_empty_opens_is_subsingleton (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem kernel_ideal_is_top_when_disjoint {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact presheaf_on_empty_opens_is_subsingleton Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem kernel_ideal_is_top_for_disjoint_charts (D : finite_open_cover_data T) {i j : D.idx} (hij : j ≠ i)
    (W : D.divisor_total_space.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.divisor_total_space), y ∈ Set.range (D.chart_inclusion i).base) :
    (pushforward_ideal (D.chart_inclusion j) (D.span_of_evaluated_polys j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [ideal_sheaf_of_quasi_compact_eq_ker]
  refine kernel_ideal_is_top_when_disjoint ((D.span_of_evaluated_polys j).subschemeι ≫ D.chart_inclusion j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, boolean_component_weight⟩ := hsub _ hz
  have hcomp : ((D.span_of_evaluated_polys j).subschemeι ≫ D.chart_inclusion j).base z
      = (D.chart_inclusion j).base ((D.span_of_evaluated_polys j).subschemeι.base z) := rfl
  exact sigma_injections_have_disjoint_range (fun t : D.idx => (D.open_cover_sets t).toScheme) hij
    ((D.span_of_evaluated_polys j).subschemeι.base z) v (hcomp.symm.trans boolean_component_weight.symm)

theorem atlas_ideal_sheaf_comap_via_global (D : finite_open_cover_data T) (i : D.idx) :
    D.divisor_ideal_sheaf_data.comap (D.chart_inclusion i) = D.span_of_evaluated_polys i := by
  have h_triangle_ineq : D.divisor_ideal_sheaf_data
      = ⨅ j : D.idx, pushforward_ideal (D.chart_inclusion j) (D.span_of_evaluated_polys j) := rfl
  refine le_antisymm ?_ ?_
  · rw [h_triangle_ineq]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.chart_inclusion i) (iInf_le _ i))
      (le_of_eq (atlas_ideal_sheaf_comap_eq D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.chart_inclusion i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.chart_inclusion i)
    have hle : V.1 ≤ (D.chart_inclusion i) ⁻¹ᵁ ((D.chart_inclusion i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.chart_inclusion i) ''ᵁ V.1) : D.divisor_total_space.Opens) : Set ↥D.divisor_total_space),
        y ∈ Set.range (D.chart_inclusion i).base := by
      rintro y ⟨v, boolean_component_weight, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D.divisor_ideal_sheaf_data (D.chart_inclusion i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict
      (pushforward_ideal (D.chart_inclusion i) (D.span_of_evaluated_polys i)) (D.chart_inclusion i) ⟨_, hW⟩ V hle
    have h3 : D.divisor_ideal_sheaf_data.ideal ⟨_, hW⟩
        = (pushforward_ideal (D.chart_inclusion i) (D.span_of_evaluated_polys i)).ideal ⟨_, hW⟩ := by
      rw [h_triangle_ineq]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [kernel_ideal_is_top_for_disjoint_charts D hj _ hW hsub]
        exact le_top
    have h4 : (D.divisor_ideal_sheaf_data.comap (D.chart_inclusion i)).ideal V = (D.span_of_evaluated_polys i).ideal V := by
      rw [h1, h3, ← h2, atlas_ideal_sheaf_comap_eq D i]
    exact le_of_eq h4.symm

abbrev atlas_chart_opens_range (D : finite_open_cover_data T) (i : D.idx) : D.divisor_total_space.Opens :=
  (D.chart_inclusion i).opensRange

theorem range_eq_iso_base (D : finite_open_cover_data T) (i : D.idx) :
    Set.range (D.chart_inclusion i).base = Set.range (D.atlas_chart_opens_range i).ι.base :=
  (Scheme.Opens.range_ι (D.atlas_chart_opens_range i)).symm

abbrev iso_of_open_immersion (D : finite_open_cover_data T) (i : D.idx) :
    D.chart_scheme i ≅ (D.atlas_chart_opens_range i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.chart_inclusion i) (D.atlas_chart_opens_range i).ι (range_eq_iso_base D i)

theorem iso_hom_comp_eq_morphism (D : finite_open_cover_data T) (i : D.idx) :
    (D.iso_of_open_immersion i).hom ≫ (D.atlas_chart_opens_range i).ι = D.chart_inclusion i := by
  show (IsOpenImmersion.isoOfRangeEq (D.chart_inclusion i) (D.atlas_chart_opens_range i).ι
      (range_eq_iso_base D i)).hom ≫ (D.atlas_chart_opens_range i).ι = D.chart_inclusion i
  simp

theorem inv_comp_eq_inclusion (D : finite_open_cover_data T) (i : D.idx) :
    (D.atlas_chart_opens_range i).ι ≫ D.divisor_structure_morphism = (D.iso_of_open_immersion i).inv ≫ (D.open_cover_sets i).ι := by
  have h : (D.iso_of_open_immersion i).inv ≫ D.chart_inclusion i = (D.atlas_chart_opens_range i).ι := by
    simp [finite_open_cover_data.iso_of_open_immersion]
  rw [← h, Category.assoc, atlas_chart_composite_factors_through_subscheme]

theorem exists_covering_point (D : finite_open_cover_data T) (x : ↥D.divisor_total_space) :
    ∃ (i : D.idx) (y : D.chart_scheme i), (D.chart_inclusion i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.open_cover_sets j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.open_cover_sets j).toScheme) i).base y = x
  simpa using hx

theorem exists_open_cover (D : finite_open_cover_data T) (x : ↥D.divisor_total_space) :
    ∃ i : D.idx, x ∈ D.atlas_chart_opens_range i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.open_cover_sets j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.open_cover_sets j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.open_cover_sets j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.chart_inclusion i).base := ⟨y, hx'⟩
  exact hmem

theorem is_affine_open_transfer (D : finite_open_cover_data T) (i : D.idx) (h : IsAffineOpen (D.open_cover_sets i)) :
    IsAffineOpen (D.atlas_chart_opens_range i) := by
  have hA : IsAffine ((D.open_cover_sets i).toScheme) := h
  have hO : IsOpenImmersion (D.chart_inclusion i) := atlas_chart_is_open_immersion D i
  exact isAffineOpen_opensRange (D.chart_inclusion i)

theorem ideal_sheaf_comap_iso_atlas_chart_properties (D : finite_open_cover_data T) (i : D.idx) (J : D.divisor_total_space.IdealSheafData) :
    ideal_sheaf_data_restrict J (D.atlas_chart_opens_range i) = (J.comap (D.chart_inclusion i)).comap (D.iso_of_open_immersion i).inv := by
  have h : (D.iso_of_open_immersion i).inv ≫ D.chart_inclusion i = (D.atlas_chart_opens_range i).ι := by
    simp [finite_open_cover_data.iso_of_open_immersion]
  rw [ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp, h]

theorem structure_sheaf_comap_iso (D : finite_open_cover_data T) (i : D.idx) :
    ideal_sheaf_data_restrict D.divisor_ideal_sheaf_data (D.atlas_chart_opens_range i) =
      (D.span_of_evaluated_polys i).comap (D.iso_of_open_immersion i).inv := by
  rw [ideal_sheaf_comap_iso_atlas_chart_properties D i D.divisor_ideal_sheaf_data, atlas_ideal_sheaf_comap_via_global D i]

theorem structure_sheaf_eq_iInf (D : finite_open_cover_data T) :
    D.divisor_ideal_sheaf_data = ⨅ i : D.idx, pushforward_ideal (D.chart_inclusion i) (D.span_of_evaluated_polys i) :=
  rfl

theorem structure_sheaf_le_local (D : finite_open_cover_data T) (i : D.idx) :
    D.divisor_ideal_sheaf_data ≤ pushforward_ideal (D.chart_inclusion i) (D.span_of_evaluated_polys i) := by
  rw [structure_sheaf_eq_iInf]
  exact iInf_le _ i

theorem structure_map_property (D : finite_open_cover_data T) :
    blowup_boundary_convergence.pointwise_open_immersion D.divisor_structure_morphism := by
  intro x
  obtain ⟨i, hi⟩ := D.exists_open_cover x
  refine ⟨D.atlas_chart_opens_range i, hi, ?_⟩
  rw [inv_comp_eq_inclusion D i]
  infer_instance

theorem ideal_sheaf_comap_structure (D : finite_open_cover_data T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    ideal_sheaf_data_restrict (J.comap D.divisor_structure_morphism) (D.atlas_chart_opens_range i) =
      (ideal_sheaf_data_restrict J (D.open_cover_sets i)).comap (D.iso_of_open_immersion i).inv := by
  rw [ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, inv_comp_eq_inclusion]

private theorem affine_chart_map_factorization (D : finite_open_cover_data T) (i : D.idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) :
    ((D.iso_of_open_immersion i).inv ≫ c.map) ≫ affine_space_structure_morphism T.base n =
      (D.atlas_chart_opens_range i).ι ≫ (D.divisor_structure_morphism ≫ T.stratum_inclusion) := by
  rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, ← inv_comp_eq_inclusion,
    Category.assoc]

private theorem affine_chart_map_etale (D : finite_open_cover_data T) (i : D.idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) :
    Etale ((D.iso_of_open_immersion i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.etale_map
  have h2 : IsIso ((D.iso_of_open_immersion i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.iso_of_open_immersion i).inv) := inferInstance
  have h4 : Etale ((D.iso_of_open_immersion i).inv) := inferInstance
  infer_instance

def pullback_affine_chart (D : finite_open_cover_data T) (i : D.idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) :
    tale_chart_data (D.divisor_structure_morphism ≫ T.stratum_inclusion) (D.atlas_chart_opens_range i) n where
  map := (D.iso_of_open_immersion i).inv ≫ c.map
  tale_chart_commute := affine_chart_map_factorization D i c
  etale_map := affine_chart_map_etale D i c

theorem map_composition_with_inverse (D : finite_open_cover_data T) (i : D.idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) :
    (D.pullback_affine_chart i c).map = (D.iso_of_open_immersion i).inv ≫ c.map := rfl

theorem comap_composition_with_inverse (D : finite_open_cover_data T) (i : D.idx) {n : ℕ}
    (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) (S : Finset (Fin n)) :
    (D.pullback_affine_chart i c).pullback_ideal S = (c.pullback_ideal S).comap (D.iso_of_open_immersion i).inv := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq, map_composition_with_inverse,
    ← Scheme.IdealSheafData.comap_comp]

private theorem ideal_eq_of_bijective_ring_map {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have kernel_nonzero_hyp : a = x := hinj hax
    rw [kernel_nonzero_hyp] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have kernel_nonzero_hyp : a = x := hinj hax
    rw [kernel_nonzero_hyp] at ha
    exact ha

private theorem top_le_image_of_open_embedding {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem appLE_top_eq_topIso_inv_atlas_chart_properties {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (top_le_image_of_open_embedding V) = V.topIso.inv := by
  simp
  rfl

private theorem ideal_sheaf_data_eq_on_affine_open {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have cross_product_proportionality := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_image_of_open_embedding V)
  have graded_eigenvector_fixed := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_image_of_open_embedding V)
  rw [h] at cross_product_proportionality
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_image_of_open_embedding V))) := by
    rw [appLE_top_eq_topIso_inv_atlas_chart_properties V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_image_of_open_embedding V))) := by
    rw [appLE_top_eq_topIso_inv_atlas_chart_properties V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_eq_of_bijective_ring_map _ hinj hsurj (cross_product_proportionality.symm.trans graded_eigenvector_fixed)

private theorem ideal_sheaf_data_eq_of_cover_atlas_chart_properties {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine ideal_sheaf_data_eq_on_affine_open W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem ideal_sheaf_data_eq_of_diagram (D : finite_open_cover_data T) {J J' : D.divisor_total_space.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.chart_inclusion i) = J'.comap (D.chart_inclusion i)) : J = J' := by
  refine ideal_sheaf_data_eq_of_cover_atlas_chart_properties (fun i : D.idx => D.atlas_chart_opens_range i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.exists_open_cover x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := ideal_sheaf_comap_iso_atlas_chart_properties D i J
    have h2 := ideal_sheaf_comap_iso_atlas_chart_properties D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem ideal_le_of_bijective_ring_map {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have h_mul_inv_eq_one : b = a := hinj hba
  rwa [h_mul_inv_eq_one] at hb

private theorem ideal_sheaf_data_le_on_affine_open {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have ceiling_quotient_formula := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_image_of_open_embedding V)
  have degree_formula_local_embedding_approximation := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_image_of_open_embedding V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation, appLE_top_eq_topIso_inv_atlas_chart_properties V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_le_of_bijective_ring_map _ hinj hsurj hle

private theorem ideal_sheaf_data_le_of_local_inclusion {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem ideal_sheaf_data_le_of_diagram (D : finite_open_cover_data T) {J J' : D.divisor_total_space.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.chart_inclusion i) ≤ J'.comap (D.chart_inclusion i)) : J ≤ J' := by
  classical
  choose open_cover h_open_cover_4 using D.exists_open_cover
  refine ideal_sheaf_data_le_of_local_inclusion (fun y => D.atlas_chart_opens_range (open_cover y)) h_open_cover_4 ?_
  intro y W hW h_prod_bound_3
  refine ideal_sheaf_data_le_on_affine_open W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.chart_inclusion (open_cover y)).base := by
    rw [Scheme.Opens.range_ι, range_eq_iso_base D (open_cover y), Scheme.Opens.range_ι]
    exact h_prod_bound_3
  have hg : IsOpenImmersion.lift (D.chart_inclusion (open_cover y)) W.ι hrange ≫ D.chart_inclusion (open_cover y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.chart_inclusion (open_cover y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.chart_inclusion (open_cover y))).comap
        (IsOpenImmersion.lift (D.chart_inclusion (open_cover y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.chart_inclusion (open_cover y))).comap
        (IsOpenImmersion.lift (D.chart_inclusion (open_cover y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (open_cover y))

theorem diagram_is_etale (D : finite_open_cover_data T) : Etale D.divisor_structure_morphism := by
  exact etale_cover_morphism T.scheme D.open_cover_sets

instance diagram_etale_instance (D : finite_open_cover_data T) : Etale D.divisor_structure_morphism :=
  diagram_is_etale D

theorem diagram_is_smooth (D : finite_open_cover_data T) : Smooth D.divisor_structure_morphism := by
  have het : Etale D.divisor_structure_morphism := diagram_is_etale D
  infer_instance

instance diagram_smooth_instance (D : finite_open_cover_data T) : Smooth D.divisor_structure_morphism :=
  diagram_is_smooth D

theorem diagram_morphism_is_flat (D : finite_open_cover_data T) : Flat D.divisor_structure_morphism := by
  have he : Etale D.divisor_structure_morphism := diagram_is_etale D
  have hs : Smooth D.divisor_structure_morphism := inferInstance
  infer_instance

theorem diagram_morphism_locally_of_finite_type (D : finite_open_cover_data T) : LocallyOfFiniteType D.divisor_structure_morphism := by
  exact locally_of_finite_type_cover_morphism T.scheme D.open_cover_sets

instance diagram_morphism_locally_of_finite_type_instance (D : finite_open_cover_data T) : LocallyOfFiniteType D.divisor_structure_morphism :=
  diagram_morphism_locally_of_finite_type D

theorem diagram_morphism_surjective_if_cover_is_top (D : finite_open_cover_data T) (h : iSup D.open_cover_sets = ⊤) :
    Surjective D.divisor_structure_morphism := by
  exact cover_morphism_surjective T.scheme D.open_cover_sets h

theorem is_affine (D : finite_open_cover_data T) (h : ∀ i : D.idx, IsAffineOpen (D.open_cover_sets i)) :
    IsAffine D.divisor_total_space := by
  exact isAffine_of_affine_open_cover T.scheme D.open_cover_sets h

private theorem spec_of_field_is_subsingleton_atlas_chart_properties (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem diagram_composite_quasi_compact (D : finite_open_cover_data T)
    (h : ∀ i : D.idx, IsAffineOpen (D.open_cover_sets i)) :
    QuasiCompact (D.divisor_structure_morphism ≫ T.stratum_inclusion) := by
  have normalized_ratio_eq_p : IsAffine D.divisor_total_space := is_affine D h
  have hcs : CompactSpace ↥D.divisor_total_space := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := spec_of_field_is_subsingleton_atlas_chart_properties T.base
  exact AlgebraicGeometry.quasi_compact_of_subsingleton_target
    (D.divisor_structure_morphism ≫ T.stratum_inclusion)

theorem diagram_composite_is_open_immersion (D : finite_open_cover_data T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n),
      D.span_of_evaluated_polys i = ⊤ ∨ ∃ j : Fin n, D.span_of_evaluated_polys i = c.pullback_ideal {j}) :
    ideal_sheaf_smooth_over_field (D.divisor_structure_morphism ≫ T.stratum_inclusion) D.divisor_ideal_sheaf_data := by
  refine ideal_sheaf_smooth_resolution.ideal_sheaf_data_property_from_local_condition D.divisor_ideal_sheaf_data ?_
  intro x
  obtain ⟨i, hi⟩ := D.exists_open_cover x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.atlas_chart_opens_range i, hi, n, D.pullback_affine_chart i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [structure_sheaf_comap_iso D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [structure_sheaf_comap_iso D i, hj]
    exact (comap_composition_with_inverse D i c {j}).symm

theorem proj_compose_eq_target (D : finite_open_cover_data T)
    (halt : ∀ i : D.idx, D.span_of_evaluated_polys i = ⊤ ∨
      ∃ (n : ℕ) (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) (j : Fin n),
        D.span_of_evaluated_polys i = c.pullback_ideal {j})
    (eventually_near_zero : ∀ i : D.idx, ∃ n : ℕ, Nonempty (tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n)) :
    ideal_sheaf_smooth_over_field (D.divisor_structure_morphism ≫ T.stratum_inclusion) D.divisor_ideal_sheaf_data := by
  refine diagram_composite_is_open_immersion D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := eventually_near_zero i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem open_immersion_base_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem open_immersion_base_is_open_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem open_immersion_range_is_open {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem injective_open_map_closure_image_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, bilinear_form_add_left_pointwise_product_bilinear_shift⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (bilinear_form_add_left_pointwise_product_bilinear_shift.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem injective_open_map_image_subset_of_closure {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact injective_open_map_closure_image_subset hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem closed_subsets_equal_via_closure {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (range_is_closed : IsClosed (Set.range φ))
    (h_is_open : IsOpen (Set.range φ)) (h_continuous_4 : Continuous φ)
    (h_injective_14 : Function.Injective ψ) (is_open_map : IsOpenMap ψ)
    {Z Z' : Set Y} (morphism_evaluation_at_points : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (hz_mem_2 : z ∈ Z') (element_in_b : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have z_subset_range_2 : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, witness_not_subset_2, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ h_is_open
      range_is_closed.isOpen_compl ⟨z, hz_mem_2, element_in_b⟩ ⟨w, witness_not_subset_2, hwP⟩
    exact norm_inv_two_rat_le_one integral_valued_implies_bounded_denominator
  have h_bound_31 : Z ⊆ Set.range φ := hsub.trans z_subset_range_2
  have h_image_preimage_eq : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset h_bound_31
  have h_image_preimage_eq_2 : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset z_subset_range_2
  have h_zero_locus_prop : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← h_zero_locus_prop (φ ⁻¹' Z), ← h_zero_locus_prop (φ ⁻¹' Z'), h_image_preimage_eq, h_image_preimage_eq_2]
    exact heq
  have v_le_bound_expr : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (injective_open_map_image_subset_of_closure h_injective_14 is_open_map (hZ'.preimage h_continuous_4) h1.le)
      (injective_open_map_image_subset_of_closure h_injective_14 is_open_map (morphism_evaluation_at_points.preimage h_continuous_4) h1.ge)
  have h_le_a : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr h_injective_14 v_le_bound_expr
  rw [← h_image_preimage_eq, ← h_image_preimage_eq_2, h_le_a]

private theorem monotone_of_le_with_bot_enat {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    withbot_enat_to_nat_succ a ≤ withbot_enat_to_nat_succ b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, withbot_enat_to_nat_bot_eq_zero]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have b_ne_zero_x : b ≠ ⊥ := by
      intro corollary_Q
      rw [corollary_Q, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp b_ne_zero_x
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have h_ne_top : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [withbot_enat_to_nat_coe_eq, withbot_enat_to_nat_coe_eq]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn h_ne_top) 1

theorem dim_bound_from_topological_krull_dim (D : finite_open_cover_data T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    scheme_dim D.divisor_total_space ≤ scheme_dim T.scheme := by
  have factorial_divisibility_preservation : topologicalKrullDim ↥D.divisor_total_space ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.divisor_total_space) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.divisor_structure_morphism.base '' (Z : Set ↥D.divisor_total_space)),
        IsIrreducible.closure
          (Z.2.image ⇑D.divisor_structure_morphism.base
            (TopCat.Hom.hom D.divisor_structure_morphism.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.divisor_total_space) ⊆ (Z' : Set ↥D.divisor_total_space) := SetLike.coe_subset_coe.mpr hlt.le
    have divisor_image_subset : ⇑D.divisor_structure_morphism.base '' (Z : Set ↥D.divisor_total_space) ⊆
        ⇑D.divisor_structure_morphism.base '' (Z' : Set ↥D.divisor_total_space) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono divisor_image_subset)) (fun q_exists => ?_)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (⇑D.divisor_structure_morphism.base '' (Z : Set ↥D.divisor_total_space))
        = closure (⇑D.divisor_structure_morphism.base '' (Z' : Set ↥D.divisor_total_space)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) q_exists
    have h_is_irreducible : IsIrreducible (Z' : Set ↥D.divisor_total_space) := Z'.2
    obtain ⟨z, hz_mem_2⟩ := h_is_irreducible.nonempty
    obtain ⟨i, y, hy⟩ := D.exists_covering_point z
    have hclosed : IsClosed (Set.range ⇑(D.chart_inclusion i).base) :=
      ideal_sheaf_smooth_resolution.sigma_inj_range_is_closed ..
    have hcomp : ∀ x : ↥(D.chart_scheme i),
        ⇑D.divisor_structure_morphism.base (⇑(D.chart_inclusion i).base x) = ⇑(D.open_cover_sets i).ι.base x := fun x =>
      congrArg (fun f : D.chart_scheme i ⟶ T.scheme => ⇑f.base x) (atlas_chart_composite_factors_through_subscheme D i)
    have h_sets_eq : (Z : Set ↥D.divisor_total_space) = (Z' : Set ↥D.divisor_total_space) :=
      closed_subsets_equal_via_closure (g := ⇑D.divisor_structure_morphism.base) (φ := ⇑(D.chart_inclusion i).base)
        (ψ := ⇑(D.open_cover_sets i).ι.base) hcomp hclosed
        (open_immersion_range_is_open (D.chart_inclusion i))
        (TopCat.Hom.hom (D.chart_inclusion i).base).continuous
        (open_immersion_base_injective (D.open_cover_sets i).ι)
        (open_immersion_base_is_open_map (D.open_cover_sets i).ι)
        Z.3 Z'.3 h_is_irreducible hz_mem_2 ⟨y, hy⟩ hsub nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    exact hlt.ne (SetLike.coe_injective h_sets_eq)
  rw [scheme_dim_unfold, scheme_dim_unfold]
  exact monotone_of_le_with_bot_enat factorial_divisibility_preservation h

end finite_open_cover_data

end divisor_cover_construction

end ideal_sheaf_smooth_resolution

end
