import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace ideal_sheaf_smooth_resolution

private theorem ideal_map_iso_principal {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsIso φ]
    (J : Ideal R) (s : S) (h : J.map φ.hom = Ideal.span {s}) :
    J = Ideal.span {(CategoryTheory.inv φ).hom s} := by
  have hcomp : (CategoryTheory.inv φ).hom.comp φ.hom = RingHom.id R := by
    ext x
    simp
  calc J = (J.map φ.hom).map (CategoryTheory.inv φ).hom := by
        rw [Ideal.map_map, hcomp, Ideal.map_id]
    _ = (Ideal.span {s}).map (CategoryTheory.inv φ).hom := by rw [h]
    _ = Ideal.span {(CategoryTheory.inv φ).hom s} := by rw [Ideal.map_span, Set.image_singleton]

private theorem open_immersion_appLE_is_iso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {W : X.Opens} {V : Y.Opens} (hV : f ''ᵁ W = V) (e : W ≤ f ⁻¹ᵁ V) :
    IsIso (f.appLE V W e) := by
  subst hV
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

private theorem exists_affine_open_contained {X : Scheme.{u}} (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ (V : X.Opens) ≤ W := by
  obtain ⟨define_val_composition, hVs, hxV, hVW⟩ :=
    (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open
      (show x ∈ (W : Set X) from hx) W.isOpen
  obtain ⟨V, hs_witness, rfl⟩ := hVs
  exact ⟨⟨V, hs_witness⟩, hxV, fun y hy => hVW hy⟩

theorem locally_principal_ideal.open_immersion_preserves_gen_generic {X U : Scheme.{u}}
    {I : X.IdealSheafData} (hI : locally_principal_ideal I) (f : U ⟶ X) [IsOpenImmersion f] :
    locally_principal_ideal (I.comap f) := by
  intro x
  obtain ⟨V, g, hxV, hg, h_v_extra⟩ := hI (f.base x)
  have main_result_instance_witt_vector_weight_filtration : IsAffineOpen (V : X.Opens) := V.2
  obtain ⟨W, hxW, h_prod_bound_3⟩ := exists_affine_open_contained x (f ⁻¹ᵁ (V : X.Opens)) hxV
  have applied : IsAffineOpen (W : U.Opens) := W.2
  have h_base_in_image_2 : f.base x ∈ (f ''ᵁ (W : U.Opens)) := ⟨x, hxW, rfl⟩
  obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := main_result_instance_witt_vector_weight_filtration.exists_basicOpen_le (⟨f.base x, h_base_in_image_2⟩ : (f ''ᵁ (W : U.Opens))) hxV
  have preimage_le_opens : f ⁻¹ᵁ (X.basicOpen r) ≤ (W : U.Opens) := by
    rw [← Scheme.Hom.preimage_image_eq f (W : U.Opens)]
    exact fun y hy => hr1 hy
  have scaled_transcendence_basis : U.basicOpen ((f.appLE (V : X.Opens) (W : U.Opens) h_prod_bound_3).hom r)
      = f ⁻¹ᵁ (X.basicOpen r) := by
    rw [show (f.appLE (V : X.Opens) (W : U.Opens) h_prod_bound_3).hom r
          = (U.presheaf.map (homOfLE h_prod_bound_3).op).hom ((f.app (V : X.Opens)).hom r) from rfl,
      Scheme.basicOpen_res, ← Scheme.preimage_basicOpen]
    exact inf_eq_right.mpr preimage_le_opens
  have h_last_hypothesis_3 : IsAffineOpen (f ⁻¹ᵁ (X.basicOpen r)) := by
    rw [← scaled_transcendence_basis]
    exact applied.basicOpen _
  have basic_open_subset : X.basicOpen r ≤ f.opensRange := by
    intro y hy
    obtain ⟨z, _, hz⟩ := hr1 hy
    exact ⟨z, hz⟩
  have h_zero_locus_prop : f ''ᵁ (f ⁻¹ᵁ (X.basicOpen r)) = X.basicOpen r :=
    (f.image_preimage_eq_opensRange_inf (X.basicOpen r)).trans (inf_eq_right.mpr basic_open_subset)
  have : IsIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl) :=
    open_immersion_appLE_is_iso f h_zero_locus_prop le_rfl
  have e1 : (I.ideal V).map (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
      = I.ideal ⟨X.basicOpen r, main_result_instance_witt_vector_weight_filtration.basicOpen r⟩ := I.map_ideal_basicOpen V r
  rw [h_v_extra, Ideal.map_span, Set.image_singleton] at e1
  refine ⟨⟨f ⁻¹ᵁ (X.basicOpen r), h_last_hypothesis_3⟩,
    (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom g), norm_inv_two_real_le_one, ?_, ?_⟩
  · refine ring_iso_preserves_nonzero_divisors
      (asIso (f.appLE (X.basicOpen r) (f ⁻¹ᵁ (X.basicOpen r)) le_rfl)) ?_
    have := main_result_instance_witt_vector_weight_filtration.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(X, X.basicOpen r) hg
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := I.comap_ideal_eq_ideal_map_restrict f ⟨X.basicOpen r, main_result_instance_witt_vector_weight_filtration.basicOpen r⟩
      ⟨f ⁻¹ᵁ (X.basicOpen r), h_last_hypothesis_3⟩ le_rfl
    rw [← e1, Ideal.map_span, Set.image_singleton] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    exact map_commutes_homogeneous_component_linear_forms_and_integrality_conditions

theorem locally_principal_ideal.normalized_blowup_local_check {X : Scheme.{u}} (I : X.IdealSheafData)
    {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, locally_principal_ideal (I.comap (f i))) :
    locally_principal_ideal I := by
  intro x
  obtain ⟨i, u, hu⟩ := hcover x
  obtain ⟨W, s, hxW, hs, hWs⟩ := h i u
  have applied : IsAffineOpen (W : (U i).Opens) := W.2
  have h_affine_open_4 : IsAffineOpen (f i ''ᵁ (W : (U i).Opens)) := applied.image_of_isOpenImmersion (f i)
  have hpre : (f i) ⁻¹ᵁ (f i ''ᵁ (W : (U i).Opens)) = (W : (U i).Opens) :=
    Scheme.Hom.preimage_image_eq (f i) _
  have e : (W : (U i).Opens) ≤ (f i) ⁻¹ᵁ (f i ''ᵁ (W : (U i).Opens)) := hpre.ge
  have : IsIso ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e) :=
    open_immersion_appLE_is_iso (f i) rfl e
  have key := I.comap_ideal_eq_ideal_map_restrict (f i) ⟨f i ''ᵁ (W : (U i).Opens), h_affine_open_4⟩ W e
  rw [hWs] at key
  refine ⟨⟨f i ''ᵁ (W : (U i).Opens), h_affine_open_4⟩,
    (CategoryTheory.inv ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e)).hom s,
    ?_, ?_, ?_⟩
  · exact ⟨u, hxW, hu⟩
  · exact ring_iso_preserves_nonzero_divisors
      (asIso (CategoryTheory.inv
        ((f i).appLE (f i ''ᵁ (W : (U i).Opens)) (W : (U i).Opens) e))) hs
  · exact ideal_map_iso_principal _ _ _ key.symm

theorem normalized_blowup.flatness_restrict {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) (U : X.Opens) :
    normalized_blowup (π ∣_ U) (I.comap U.ι) := by
  have key : ∀ {W : Scheme.{u}} (g : W ⟶ U.toScheme),
      (I.comap U.ι).comap g = I.comap (g ≫ U.ι) := by
    intro W g
    rw [Scheme.IdealSheafData.comap_comp]
  constructor
  · rw [key (π ∣_ U), morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
    exact h.1.open_immersion_preserves_gen_generic (π ⁻¹ᵁ U).ι
  · intro W g hg
    rw [key g] at hg
    obtain ⟨k, hk, hk'⟩ := h.2 W (g ≫ U.ι) hg
    have hrange : Set.range ⇑k.base ⊆ Set.range ⇑(π ⁻¹ᵁ U).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      show π.base (k.base w) ∈ U
      have h1 : (k ≫ π).base w = (g ≫ U.ι).base w := by rw [hk]
      have h2 : π.base (k.base w) = U.ι.base (g.base w) := h1
      rw [h2]
      exact (g.base w).2
    refine ⟨IsOpenImmersion.lift (π ⁻¹ᵁ U).ι k hrange, ?_, ?_⟩
    · show IsOpenImmersion.lift (π ⁻¹ᵁ U).ι k hrange ≫ π ∣_ U = g
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        IsOpenImmersion.lift_fac]
      exact hk
    · intro y hy
      have hy' : y ≫ π ∣_ U = g := hy
      rw [← cancel_mono (π ⁻¹ᵁ U).ι, IsOpenImmersion.lift_fac]
      refine hk' _ ?_
      show (y ≫ (π ⁻¹ᵁ U).ι) ≫ π = g ≫ U.ι
      rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hy']

private theorem pullback_point_lift {W U X : Scheme.{u}} (g : W ⟶ X) (f : U ⟶ X)
    [IsOpenImmersion f] (w : W) (hw : g.base w ∈ Set.range ⇑f.base) :
    ∃ z : ↥(pullback g f), (pullback.fst g f).base z = w := by
  have hrange : Set.range ⇑((g ⁻¹ᵁ f.opensRange).ι ≫ g).base ⊆ Set.range ⇑f.base := by
    rintro _ ⟨v, rfl⟩
    exact v.2
  have hl : IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange ≫ f
      = (g ⁻¹ᵁ f.opensRange).ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have hm := pullback.lift_fst (g ⁻¹ᵁ f.opensRange).ι
    (IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange) hl.symm
  refine ⟨(pullback.lift (g ⁻¹ᵁ f.opensRange).ι
    (IsOpenImmersion.lift f ((g ⁻¹ᵁ f.opensRange).ι ≫ g) hrange) hl.symm).base
      ⟨w, show w ∈ g ⁻¹ᵁ f.opensRange from hw⟩, ?_⟩
  have h3 := congrArg (fun t : (g ⁻¹ᵁ f.opensRange).toScheme ⟶ W => t.base
    ⟨w, show w ∈ g ⁻¹ᵁ f.opensRange from hw⟩) hm
  exact h3

private noncomputable def open_cover_by_pullbacks {X W : Scheme.{u}} {ι : Type v} (U : ι → Scheme.{u})
    (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i => pullback g (f i)) (fun i => pullback.fst g (f i))
    (fun w => by
      obtain ⟨i, hi⟩ := hcover (g.base w)
      obtain ⟨z, hz⟩ := pullback_point_lift g (f i) w hi
      exact ⟨i, z, hz⟩)
    (fun i => inferInstance)

private theorem morphism_ext_from_open_cover_ideal_sheaf_smooth_resolution {X W T : Scheme.{u}} {ι : Type v}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X) {a b : W ⟶ T}
    (h : ∀ i, pullback.fst g (f i) ≫ a = pullback.fst g (f i) ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext (open_cover_by_pullbacks U f hcover g) a b (fun i => ?_)
  exact h i

private theorem morphism_gluing_from_open_cover {X W T : Scheme.{u}} {ι : Type v}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base) (g : W ⟶ X)
    (k : ∀ i, pullback g (f i) ⟶ T)
    (hk : ∀ i j, pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫ k i
        = pullback.snd (pullback.fst g (f i)) (pullback.fst g (f j)) ≫ k j) :
    ∃ φ : W ⟶ T, ∀ i, pullback.fst g (f i) ≫ φ = k i := by
  have hk' : ∀ i j,
      pullback.fst ((open_cover_by_pullbacks U f hcover g).f i) ((open_cover_by_pullbacks U f hcover g).f j) ≫ k i
        = pullback.snd ((open_cover_by_pullbacks U f hcover g).f i)
            ((open_cover_by_pullbacks U f hcover g).f j) ≫ k j :=
    fun i j => hk i j
  refine ⟨Scheme.Cover.glueMorphisms (open_cover_by_pullbacks U f hcover g) k hk', fun i => ?_⟩
  exact Scheme.Cover.ι_glueMorphisms (open_cover_by_pullbacks U f hcover g) k hk' i

private theorem morphism_ext_normalized_blowup {X X' T : Scheme.{u}} (π : X' ⟶ X)
    (I : X.IdealSheafData)
    {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, normalized_blowup (pullback.snd π (f i)) (I.comap (f i)))
    {a b : T ⟶ X'} (hab : a ≫ π = b ≫ π) (hc : locally_principal_ideal (I.comap (a ≫ π))) :
    a = b := by
  refine morphism_ext_from_open_cover_ideal_sheaf_smooth_resolution U f hcover (a ≫ π) fun i => ?_
  have h_nilpotent_5 : pullback.fst (a ≫ π) (f i) ≫ (a ≫ π) = pullback.snd (a ≫ π) (f i) ≫ f i :=
    pullback.condition
  have ha' : (pullback.fst (a ≫ π) (f i) ≫ a) ≫ π = pullback.snd (a ≫ π) (f i) ≫ f i := by
    rw [Category.assoc]; exact h_nilpotent_5
  have hb' : (pullback.fst (a ≫ π) (f i) ≫ b) ≫ π = pullback.snd (a ≫ π) (f i) ≫ f i := by
    rw [Category.assoc, ← hab]; exact h_nilpotent_5
  have e_le_c : locally_principal_ideal ((I.comap (f i)).comap (pullback.snd (a ≫ π) (f i))) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← h_nilpotent_5, Scheme.IdealSheafData.comap_comp]
    exact hc.open_immersion_preserves_gen_generic _
  have hAB := (h i).away_ring_hom_ext e_le_c
    (pullback.lift_snd (pullback.fst (a ≫ π) (f i) ≫ a) (pullback.snd (a ≫ π) (f i)) ha')
    (pullback.lift_snd (pullback.fst (a ≫ π) (f i) ≫ b) (pullback.snd (a ≫ π) (f i)) hb')
  have h1 := pullback.lift_fst (pullback.fst (a ≫ π) (f i) ≫ a) (pullback.snd (a ≫ π) (f i)) ha'
  have h2 := pullback.lift_fst (pullback.fst (a ≫ π) (f i) ≫ b) (pullback.snd (a ≫ π) (f i)) hb'
  rw [← h1, ← h2, hAB]

theorem normalized_blowup.normalized_blowup_local_check {X X' : Scheme.{u}} (π : X' ⟶ X)
    (I : X.IdealSheafData) {ι : Type v} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)]
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range ⇑(f i).base)
    (h : ∀ i, normalized_blowup (pullback.snd π (f i)) (I.comap (f i))) :
    normalized_blowup π I := by
  constructor
  · refine locally_principal_ideal.normalized_blowup_local_check (I.comap π) (fun i => pullback π (f i))
      (fun i => pullback.fst π (f i)) (fun x' => ?_) ?_
    · obtain ⟨i, hi⟩ := hcover (π.base x')
      obtain ⟨z, hz⟩ := pullback_point_lift π (f i) x' hi
      exact ⟨i, z, hz⟩
    · intro i
      have hq : (I.comap π).comap (pullback.fst π (f i))
          = (I.comap (f i)).comap (pullback.snd π (f i)) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullback.condition]
      rw [hq]
      exact (h i).1
  · intro W g hg
    have e_le_c : ∀ i, locally_principal_ideal ((I.comap (f i)).comap (pullback.snd g (f i))) := by
      intro i
      have hq : (I.comap (f i)).comap (pullback.snd g (f i))
          = (I.comap g).comap (pullback.fst g (f i)) := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          pullback.condition]
      rw [hq]
      exact hg.open_immersion_preserves_gen_generic _
    choose k from_membership _ using fun i => (h i).2 (pullback g (f i)) (pullback.snd g (f i)) (e_le_c i)
    have h_pullback_comm : ∀ i, k i ≫ pullback.fst π (f i) ≫ π = pullback.fst g (f i) ≫ g := by
      intro i
      rw [pullback.condition, ← Category.assoc, from_membership i, ← pullback.condition]
    have h_triangle_ineq_2 : ∀ i j, pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
          (k i ≫ pullback.fst π (f i))
        = pullback.snd (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
          (k j ≫ pullback.fst π (f j)) := by
      intro i j
      refine morphism_ext_normalized_blowup π I U f hcover h ?_ ?_
      · simp only [Category.assoc]
        rw [h_pullback_comm i, h_pullback_comm j, ← Category.assoc, ← Category.assoc, pullback.condition]
      · have heq : (pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
              (k i ≫ pullback.fst π (f i))) ≫ π
            = (pullback.fst (pullback.fst g (f i)) (pullback.fst g (f j)) ≫
              pullback.fst g (f i)) ≫ g := by
          rw [Category.assoc, Category.assoc, h_pullback_comm i, ← Category.assoc]
        rw [heq, Scheme.IdealSheafData.comap_comp]
        exact hg.open_immersion_preserves_gen_generic _
    obtain ⟨φ, hφ⟩ :=
      morphism_gluing_from_open_cover U f hcover g
        (fun i => k i ≫ pullback.fst π (f i)) h_triangle_ineq_2
    have h_phi_eq_comp : φ ≫ π = g := by
      refine morphism_ext_from_open_cover_ideal_sheaf_smooth_resolution U f hcover g fun i => ?_
      rw [← Category.assoc, hφ i, Category.assoc, h_pullback_comm i]
    refine ⟨φ, h_phi_eq_comp, fun y hy => ?_⟩
    have hy' : y ≫ π = g := hy
    refine morphism_ext_normalized_blowup π I U f hcover h (by rw [hy', h_phi_eq_comp]) ?_
    rw [hy']
    exact hg

end ideal_sheaf_smooth_resolution
