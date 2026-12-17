import Proofs.affine_chart_covering

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness

theorem scheme_point_in_affine_open_kaehler_differential_smoothness {X : Scheme.{0}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem ideal_germ_compatibility {X : Scheme.{0}} (I : X.IdealSheafData) {x : X}
    {U V : X.affineOpens} (hUV : U ≤ V) (hx : x ∈ U.1) (hxV : x ∈ V.1) :
    (I.ideal V).map (X.presheaf.germ V.1 x hxV).hom =
      (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  rw [← I.map_ideal' (homOfLE (show U.1 ≤ V.1 from hUV)).op, Ideal.map_map,
    ← CommRingCat.hom_comp, X.presheaf.germ_res]

theorem ideal_stalk_via_germ {X : Scheme.{0}} (I : X.IdealSheafData) {x : X} (U : X.affineOpens)
    (hx : x ∈ U.1) : stalk_ideal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  apply le_antisymm
  · rw [stalk_ideal, Ideal.span_le]
    rintro _ ⟨V, hxV, a, ha, rfl⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hxV⟩
    have hWV : X.affineBasicOpen g ≤ V := X.affineBasicOpen_le g
    have hWU : X.affineBasicOpen g ≤ U := by
      change X.basicOpen g ≤ U.1
      rw [← hfg]
      exact X.basicOpen_le f
    have hxW : x ∈ (X.affineBasicOpen g).1 := by
      change x ∈ X.basicOpen g
      rw [← hfg]
      exact hxf
    rw [ideal_germ_compatibility I hWU hxW hx, ← ideal_germ_compatibility I hWV hxW hxV]
    exact Ideal.mem_map_of_mem _ ha
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.subset_span ⟨U, hx, a, ha, rfl⟩

theorem presheaf_map_top_is_identity {X Y : Scheme.{0}} (f : X ⟶ Y) :
    X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ :=
  X.presheaf.map_id _

theorem presheaf_map_top_self_is_identity {X : Scheme.{0}} :
    X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ :=
  X.presheaf.map_id _

theorem comap_ideal_on_affine_scheme {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Y.IdealSheafData) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  apply le_antisymm
  · have hle : I.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        ((I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
        Scheme.IdealSheafData.ofIdealTop_ideal, presheaf_map_top_is_identity]
      intro a ha
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem f.appTop.hom ha)
    refine (hle ⟨⊤, isAffineOpen_top X⟩).trans ?_
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, presheaf_map_top_self_is_identity]
    exact Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ha
  · have hle := Scheme.IdealSheafData.le_map_comap I f ⟨⊤, isAffineOpen_top Y⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hle
    exact Ideal.map_le_of_le_comap hle

theorem ideal_sheaf_comap_affine_stalk {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Y.IdealSheafData) (x : X) :
    stalk_ideal (I.comap f) x = (stalk_ideal I (f x)).map (f.stalkMap x).hom := by
  rw [ideal_stalk_via_germ _ ⟨⊤, isAffineOpen_top X⟩ (show x ∈ (⊤ : X.Opens) from trivial),
    ideal_stalk_via_germ _ ⟨⊤, isAffineOpen_top Y⟩ (show f x ∈ (⊤ : Y.Opens) from trivial),
    comap_ideal_on_affine_scheme, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap]
  rfl

theorem ideal_comap_iso_eq_map {R S : CommRingCat.{0}} (e : R ≅ S) (J : Ideal R) :
    J.comap e.inv.hom = J.map e.hom.hom :=
  Ideal.comap_symm e.commRingCatIsoToRingEquiv

theorem ideal_sheaf_comap_open_immersion_stalk {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (x : X) :
    stalk_ideal (I.comap f) x = (stalk_ideal I (f x)).map (f.stalkMap x).hom := by
  obtain ⟨U, hx⟩ := scheme_point_in_affine_open_kaehler_differential_smoothness x
  have hU : IsAffineOpen U.1 := U.2
  have hfx : f x ∈ f ''ᵁ U.1 := (Scheme.Hom.apply_mem_image_iff f).mpr hx
  rw [ideal_stalk_via_germ _ U hx, ideal_stalk_via_germ _ ⟨f ''ᵁ U.1, hU.image_of_isOpenImmersion f⟩ hfx,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ideal_comap_iso_eq_map, Ideal.map_map,
    Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap,
    Scheme.Hom.appIso_hom, Category.assoc, X.presheaf.germ_res]

theorem ideal_map_iso_injective {R S : CommRingCat.{0}} (φ : R ⟶ S) [IsIso φ] {J K : Ideal R}
    (h : J.map φ.hom = K.map φ.hom) : J = K := by
  have := congrArg (Ideal.map (inv φ).hom) h
  simpa [Ideal.map_map, ← CommRingCat.hom_comp] using this

theorem ideal_sheaf_stalk_map_congr {X Y : Scheme.{0}} (I : Y.IdealSheafData) (x : X) (g h : X ⟶ Y)
    (hgh : g = h) :
    (stalk_ideal I (g x)).map (g.stalkMap x).hom = (stalk_ideal I (h x)).map (h.stalkMap x).hom := by
  subst hgh
  rfl

theorem ideal_sheaf_comap_stalk_eq {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData) (x : X) :
    stalk_ideal (I.comap f) x = (stalk_ideal I (f.base x)).map (f.stalkMap x).hom := by
  obtain ⟨V, hfx⟩ := scheme_point_in_affine_open_kaehler_differential_smoothness (f.base x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((f ⁻¹ᵁ V.1 : X.Opens) : Set X) from hfx) (f ⁻¹ᵁ V.1).2
  have e : U ≤ f ⁻¹ᵁ V.1 := hUV
  have : IsAffine U := hU
  have : IsAffine V.1 := V.2
  obtain ⟨x', rfl⟩ : ∃ x' : ((U : X.Opens) : Scheme.{0}), Scheme.Opens.ι U x' = x :=
    ⟨⟨x, hxU⟩, rfl⟩
  have h1 := ideal_sheaf_comap_open_immersion_stalk (Scheme.Opens.ι U) (I.comap f) x'
  have h3 := ideal_sheaf_comap_affine_stalk (f.resLE V.1 U e) (I.comap (Scheme.Opens.ι V.1)) x'
  have h4 := ideal_sheaf_comap_open_immersion_stalk (Scheme.Opens.ι V.1) I
    (f.resLE V.1 U e x')
  have e2 : (I.comap (Scheme.Opens.ι V.1)).comap (f.resLE V.1 U e) =
      (I.comap f).comap (Scheme.Opens.ι U) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Scheme.Hom.resLE_comp_ι]
  rw [h4, Ideal.map_map, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp, e2] at h3
  have h5 := h1.symm.trans (h3.trans (ideal_sheaf_stalk_map_congr I x' _ _
    (Scheme.Hom.resLE_comp_ι f e)))
  rw [Scheme.Hom.stalkMap_comp] at h5
  exact ideal_map_iso_injective _ (h5.trans (Ideal.map_map
    (Scheme.Hom.stalkMap f (Scheme.Opens.ι U x')).hom
    (Scheme.Hom.stalkMap (Scheme.Opens.ι U) x').hom).symm)

theorem ideal_sheaf_radical_stalk {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) :
    stalk_ideal I.radical x = (stalk_ideal I x).radical := by
  obtain ⟨U, hx⟩ := scheme_point_in_affine_open_kaehler_differential_smoothness x
  have hU : IsAffineOpen U.1 := U.2
  rw [ideal_stalk_via_germ _ U hx, ideal_stalk_via_germ _ U hx, Scheme.IdealSheafData.radical_ideal]
  let := X.presheaf.algebra_section_stalk (U := U.1) ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.map_radical (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U)

theorem ideal_sheaf_bot_stalk {X : Scheme.{0}} (x : X) : stalk_ideal (⊥ : X.IdealSheafData) x = ⊥ := by
  obtain ⟨U, hx⟩ := scheme_point_in_affine_open_kaehler_differential_smoothness x
  rw [ideal_stalk_via_germ _ U hx]
  exact Ideal.map_bot

theorem support_comap_eq_radical {X X' : Scheme.{0}} (f : X' ⟶ X) (J : X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.vanishing_ideal_pullback f J.support = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap]
  rfl

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness
