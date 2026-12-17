import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_spec
import Background.locally_principal_ideal_sheaf
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace ideal_sheaf_smooth_resolution

private theorem ideal_map_ring_iso_inv_hom {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem normalized_blowup.ring_hom_factorization_derivation_valuation_restriction_tools_dup {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def normalized_blowup.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) : W ⟶ X' :=
  (h.ring_hom_factorization_derivation_valuation_restriction_tools_dup g hg).choose

theorem normalized_blowup.lift_factors_through_pi {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.ring_hom_factorization_derivation_valuation_restriction_tools_dup g hg).choose_spec

end

theorem normalized_blowup.lift_injective_chain_submodule_lifts {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : locally_principal_ideal (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.away_hom_ext hg ha hb

theorem normalized_blowup.lifting_property_iso_invariance {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) (e : X ≅ Y) :
    normalized_blowup (π ≫ e.hom) (I.comap e.inv) := by
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact h.1
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ e.inv) hg
    refine ⟨a, ?_, ?_⟩
    · show a ≫ π ≫ e.hom = g
      rw [← Category.assoc, ha, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro b hb
      have hb' : b ≫ π ≫ e.hom = g := hb
      refine hu b ?_
      show b ≫ π = g ≫ e.inv
      rw [← hb']
      simp

theorem normalized_blowup.lifting_property_open_immersion_stable {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) (f : U ⟶ X) [IsOpenImmersion f] :
    normalized_blowup (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.open_immersion_preserves_gen_generic (pullback.fst π f)
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ f) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π f = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π f) ≫ π = g ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

private theorem lifting_exists_over_affine_spec (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), normalized_blowup π I := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Ideal R, ideal_sheaf_data_of_ideal J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [ideal_sheaf_data_ideal_on_top, ideal_map_ring_iso_inv_hom]
  refine ⟨proj_scheme_of_ideal J, blowup_to_spec_2.blowup_to_spec J, ?_⟩
  rw [← left_kernel_of_one_minus_eps]
  exact closed_immersion_is_closed_embedding J

theorem lifting_exists_over_spec (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), normalized_blowup π I :=
  lifting_exists_over_affine_spec (R : Type u) I

theorem lifting_exists_over_affine_scheme (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), normalized_blowup π I := by
  obtain ⟨Y, π, hπ⟩ := lifting_exists_over_spec Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.lifting_property_iso_invariance X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem base_composition_pointwise {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem open_subset_inclusion_image {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem comap_condition_open_immersion {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : locally_principal_ideal (I.comap z)) :
    locally_principal_ideal (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.open_immersion_preserves_gen_generic u

private theorem identity_base_map_surjective (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem pullback_mono_cancellation {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def is_ideal_sheaf_closure {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ locally_principal_ideal (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), locally_principal_ideal (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem ideal_sheaf_closure_uniqueness {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : is_ideal_sheaf_closure I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : locally_principal_ideal (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def ideal_sheaf_closure_lift {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : is_ideal_sheaf_closure I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : locally_principal_ideal (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem ideal_sheaf_closure_lift_factors {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : is_ideal_sheaf_closure I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : locally_principal_ideal (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    ideal_sheaf_closure_lift hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem closed_immersion_implies_closure {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : normalized_blowup p (I.comap W.ι)) : is_ideal_sheaf_closure I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy hhy_2
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact hhy_2
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : locally_principal_ideal ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have h_place_height_2 : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have h_comp_eq : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, h_place_height_2, hfac]
      exact (cancel_mono W.ι).mp h_comp_eq

private theorem ideal_sheaf_closure_inter_open {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : is_ideal_sheaf_closure I S z) (T : X.Opens) :
    is_ideal_sheaf_closure I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [base_composition_pointwise]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact open_subset_inclusion_image (z ⁻¹ᵁ T) p
  · exact comap_condition_open_immersion I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← base_composition_pointwise, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have h_place_height_2 : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact h_place_height_2
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem affine_local_closure_exists {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      normalized_blowup p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact lifting_exists_over_affine_scheme _ _

private noncomputable def affine_local_closure_scheme {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (affine_local_closure_exists I U).choose

private noncomputable def affine_local_closure_map {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    affine_local_closure_scheme I U ⟶ (U : X.Opens).toScheme :=
  (affine_local_closure_exists I U).choose_spec.choose

private theorem affine_local_closure_map_is_closed_immersion {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    normalized_blowup (affine_local_closure_map I U) (I.comap (U : X.Opens).ι) :=
  (affine_local_closure_exists I U).choose_spec.choose_spec

private noncomputable def affine_local_closure_to_X {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    affine_local_closure_scheme I U ⟶ X :=
  affine_local_closure_map I U ≫ (U : X.Opens).ι

private theorem affine_local_closure_is_closure {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    is_ideal_sheaf_closure I (U : X.Opens) (affine_local_closure_to_X I U) :=
  closed_immersion_implies_closure (affine_local_closure_map_is_closed_immersion I U)

private noncomputable def affine_local_closure_preimage_open {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (affine_local_closure_scheme I i).Opens :=
  (affine_local_closure_to_X I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def affine_local_closure_preimage_inclusion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (affine_local_closure_preimage_open I i j).toScheme ⟶ affine_local_closure_scheme I i :=
  (affine_local_closure_preimage_open I i j).ι

private theorem affine_local_closure_preimage_inclusion_eq {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    affine_local_closure_preimage_inclusion I i j = (affine_local_closure_preimage_open I i j).ι := rfl

private theorem affine_local_closure_preimage_is_open_immersion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (affine_local_closure_preimage_inclusion I i j) := by
  rw [affine_local_closure_preimage_inclusion_eq]
  infer_instance

private noncomputable def blowup_map_to_scheme {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (affine_local_closure_preimage_open I i j).toScheme ⟶ X :=
  affine_local_closure_preimage_inclusion I i j ≫ affine_local_closure_to_X I i

private theorem blowup_map_to_scheme_eq {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    blowup_map_to_scheme I i j = affine_local_closure_preimage_inclusion I i j ≫ affine_local_closure_to_X I i := rfl

private theorem blowup_map_factors_through_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    is_ideal_sheaf_closure I ((i : X.Opens) ⊓ (j : X.Opens)) (blowup_map_to_scheme I i j) :=
  ideal_sheaf_closure_inter_open (affine_local_closure_is_closure I i) (j : X.Opens)

private theorem blowup_map_base_in_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (affine_local_closure_preimage_open I i j).toScheme) :
    (blowup_map_to_scheme I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (blowup_map_factors_through_intersection I i j).1 (Set.mem_range_self p)

private theorem blowup_map_range_subset_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(blowup_map_to_scheme I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (blowup_map_base_in_intersection I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (blowup_map_base_in_intersection I i j p)).1⟩

private noncomputable def blowup_symmetry_morphism {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (affine_local_closure_preimage_open I i j).toScheme ⟶ (affine_local_closure_preimage_open I j i).toScheme :=
  ideal_sheaf_closure_lift (blowup_map_factors_through_intersection I j i) (blowup_map_to_scheme I i j)
    (blowup_map_factors_through_intersection I i j).2.1 (blowup_map_range_subset_intersection I i j)

private theorem blowup_symmetry_composite {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    blowup_symmetry_morphism I i j ≫ blowup_map_to_scheme I j i = blowup_map_to_scheme I i j :=
  ideal_sheaf_closure_lift_factors _ _ _ _

private theorem blowup_same_open_is_iso {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (affine_local_closure_preimage_inclusion I i i) := by
  have := affine_local_closure_preimage_is_open_immersion I i i
  have e2 : ((affine_local_closure_preimage_open I i i : (affine_local_closure_scheme I i).Opens) : Set (affine_local_closure_scheme I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (affine_local_closure_to_X I i).base v ∈ (i : X.Opens)
    exact (affine_local_closure_is_closure I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(affine_local_closure_preimage_inclusion I i i).base
      = Set.range ⇑(𝟙 (affine_local_closure_scheme I i) : affine_local_closure_scheme I i ⟶ affine_local_closure_scheme I i).base := by
    rw [affine_local_closure_preimage_inclusion_eq, Scheme.Opens.range_ι, e2, identity_base_map_surjective]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (affine_local_closure_preimage_inclusion I i i) (𝟙 (affine_local_closure_scheme I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem blowup_symmetry_same_is_id {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    blowup_symmetry_morphism I i i = 𝟙 ((affine_local_closure_preimage_open I i i).toScheme) := by
  have := affine_local_closure_preimage_is_open_immersion I i i
  rw [← cancel_mono (affine_local_closure_preimage_inclusion I i i)]
  refine ideal_sheaf_closure_uniqueness (affine_local_closure_is_closure I i) (blowup_map_to_scheme I i i)
    (blowup_map_factors_through_intersection I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (blowup_map_base_in_intersection I i i p)).1
  · rw [Category.assoc, ← blowup_map_to_scheme_eq, blowup_symmetry_composite]
  · rw [Category.id_comp, ← blowup_map_to_scheme_eq]

private noncomputable def triple_blowup_map_to_scheme {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ⟶ X :=
  pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_map_to_scheme I i j

private theorem triple_blowup_map_eq {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_blowup_map_to_scheme I i j k
      = pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_map_to_scheme I i j := rfl

private theorem triple_blowup_comap_property {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    locally_principal_ideal (I.comap (triple_blowup_map_to_scheme I i j k)) := by
  have := affine_local_closure_preimage_is_open_immersion I i j
  have := affine_local_closure_preimage_is_open_immersion I i k
  have h : triple_blowup_map_to_scheme I i j k
      = (pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ affine_local_closure_preimage_inclusion I i j)
        ≫ affine_local_closure_to_X I i := by
    rw [triple_blowup_map_eq, blowup_map_to_scheme_eq, Category.assoc]
  rw [h]
  exact comap_condition_open_immersion I _ (affine_local_closure_to_X I i) (affine_local_closure_is_closure I i).2.1

private theorem triple_blowup_base_in_ij {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k))) :
    (triple_blowup_map_to_scheme I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [triple_blowup_map_eq, base_composition_pointwise]
  exact (blowup_map_factors_through_intersection I i j).1 (Set.mem_range_self _)

private theorem triple_blowup_base_in_ik {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k))) :
    (triple_blowup_map_to_scheme I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : triple_blowup_map_to_scheme I i j k
      = pullback.snd (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_map_to_scheme I i k := by
    rw [triple_blowup_map_eq, blowup_map_to_scheme_eq, blowup_map_to_scheme_eq, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, base_composition_pointwise]
  exact (blowup_map_factors_through_intersection I i k).1 (Set.mem_range_self _)

private theorem triple_blowup_range_subset_i {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(triple_blowup_map_to_scheme I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (triple_blowup_base_in_ij I i j k p)).1

private theorem triple_blowup_range_subset_j {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(triple_blowup_map_to_scheme I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (triple_blowup_base_in_ij I i j k p)).2

private theorem range_base_subset_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(triple_blowup_map_to_scheme I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (triple_blowup_base_in_ij I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (triple_blowup_base_in_ik I i j k p)).2⟩

private noncomputable def blowup_transition_to_overlap {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ⟶ (affine_local_closure_preimage_open I j k).toScheme :=
  ideal_sheaf_closure_lift (blowup_map_factors_through_intersection I j k) (triple_blowup_map_to_scheme I i j k)
    (triple_blowup_comap_property I i j k) (range_base_subset_intersection I i j k)

private theorem transition_compatibility_with_projection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    blowup_transition_to_overlap I i j k ≫ blowup_map_to_scheme I j k = triple_blowup_map_to_scheme I i j k :=
  ideal_sheaf_closure_lift_factors _ _ _ _

private theorem transition_second_component_commutes {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    blowup_transition_to_overlap I i j k ≫ affine_local_closure_preimage_inclusion I j k
      = (pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_symmetry_morphism I i j)
        ≫ affine_local_closure_preimage_inclusion I j i := by
  refine ideal_sheaf_closure_uniqueness (affine_local_closure_is_closure I j) (triple_blowup_map_to_scheme I i j k)
    (triple_blowup_comap_property I i j k) (triple_blowup_range_subset_j I i j k) ?_ ?_
  · rw [Category.assoc, ← blowup_map_to_scheme_eq, transition_compatibility_with_projection]
  · rw [Category.assoc, ← blowup_map_to_scheme_eq, Category.assoc, blowup_symmetry_composite,
      triple_blowup_map_eq]

private noncomputable def blowup_cocycle_transition {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k)
      ⟶ pullback (affine_local_closure_preimage_inclusion I j k) (affine_local_closure_preimage_inclusion I j i) :=
  pullback.lift (blowup_transition_to_overlap I i j k)
    (pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_symmetry_morphism I i j)
    (transition_second_component_commutes I i j k)

private theorem cocycle_transition_unfold {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    blowup_cocycle_transition I i j k
      = pullback.lift (blowup_transition_to_overlap I i j k)
          (pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_symmetry_morphism I i j)
          (transition_second_component_commutes I i j k) := rfl

private theorem cocycle_transition_snd_factor {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    blowup_cocycle_transition I i j k ≫ pullback.snd (affine_local_closure_preimage_inclusion I j k) (affine_local_closure_preimage_inclusion I j i)
      = pullback.fst (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ≫ blowup_symmetry_morphism I i j := by
  rw [cocycle_transition_unfold]
  exact pullback.lift_snd _ _ _

private theorem cocycle_transition_compose_base {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    blowup_cocycle_transition I i j k ≫ triple_blowup_map_to_scheme I j k i
      = triple_blowup_map_to_scheme I i j k := by
  rw [triple_blowup_map_eq, cocycle_transition_unfold, ← Category.assoc, pullback.lift_fst,
    transition_compatibility_with_projection]

private theorem cocycle_condition_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    blowup_cocycle_transition I i j k ≫ blowup_cocycle_transition I j k i ≫ blowup_cocycle_transition I k i j
      = 𝟙 (pullback (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k)) := by
  have := affine_local_closure_preimage_is_open_immersion I i j
  have := affine_local_closure_preimage_is_open_immersion I i k
  refine pullback_mono_cancellation (affine_local_closure_preimage_inclusion I i j) (affine_local_closure_preimage_inclusion I i k) ?_
  refine ideal_sheaf_closure_uniqueness (affine_local_closure_is_closure I i) (triple_blowup_map_to_scheme I i j k)
    (triple_blowup_comap_property I i j k) (triple_blowup_range_subset_i I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← blowup_map_to_scheme_eq, ← triple_blowup_map_eq, cocycle_transition_compose_base,
      cocycle_transition_compose_base, cocycle_transition_compose_base]
  · simp only [Category.id_comp, Category.assoc]
    rw [← blowup_map_to_scheme_eq, ← triple_blowup_map_eq]

private noncomputable def blowup_glue_data {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => affine_local_closure_scheme I i
      V := fun p => (affine_local_closure_preimage_open I p.1 p.2).toScheme
      f := fun i j => affine_local_closure_preimage_inclusion I i j
      f_mono := fun i j => by
        have := affine_local_closure_preimage_is_open_immersion I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := affine_local_closure_preimage_is_open_immersion I i j
        have := affine_local_closure_preimage_is_open_immersion I i k
        infer_instance
      f_id := fun i => blowup_same_open_is_iso I i
      t := fun i j => blowup_symmetry_morphism I i j
      t_id := fun i => blowup_symmetry_same_is_id I i
      t' := fun i j k => blowup_cocycle_transition I i j k
      t_fac := fun i j k => cocycle_transition_snd_factor I i j k
      cocycle := fun i j k => cocycle_condition_ideal_sheaf_smooth_resolution I i j k }
  f_open := fun i j => affine_local_closure_preimage_is_open_immersion I i j

private noncomputable def blowup_scheme {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (blowup_glue_data I).glued

private noncomputable def blowup_chart_inclusion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : affine_local_closure_scheme I i ⟶ blowup_scheme I :=
  (blowup_glue_data I).ι i

private theorem blowup_chart_is_open_immersion {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (blowup_chart_inclusion I i) :=
  (blowup_glue_data I).ι_isOpenImmersion i

private theorem chart_inclusion_compat {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    blowup_symmetry_morphism I i j ≫ affine_local_closure_preimage_inclusion I j i ≫ blowup_chart_inclusion I j
      = affine_local_closure_preimage_inclusion I i j ≫ blowup_chart_inclusion I i :=
  (blowup_glue_data I).glue_condition i j

private theorem blowup_covered_by_charts_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : blowup_scheme I) :
    ∃ (j : X.affineOpens) (y : affine_local_closure_scheme I j), (blowup_chart_inclusion I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (blowup_glue_data I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem pullback_inclusion_unique_map {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (blowup_chart_inclusion I x) (blowup_chart_inclusion I y) ≫ affine_local_closure_to_X I x
      = pullback.snd (blowup_chart_inclusion I x) (blowup_chart_inclusion I y) ≫ affine_local_closure_to_X I y := by
  obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := PullbackCone.IsLimit.lift' ((blowup_glue_data I).vPullbackConeIsLimit x y)
    (pullback.fst (blowup_chart_inclusion I x) (blowup_chart_inclusion I y))
    (pullback.snd (blowup_chart_inclusion I x) (blowup_chart_inclusion I y)) pullback.condition
  have e1 : m ≫ affine_local_closure_preimage_inclusion I x y = pullback.fst (blowup_chart_inclusion I x) (blowup_chart_inclusion I y) := hm1
  have e2 : m ≫ (blowup_symmetry_morphism I x y ≫ affine_local_closure_preimage_inclusion I y x)
      = pullback.snd (blowup_chart_inclusion I x) (blowup_chart_inclusion I y) := exponential_inverse_for_level_two
  have key : affine_local_closure_preimage_inclusion I x y ≫ affine_local_closure_to_X I x
      = (blowup_symmetry_morphism I x y ≫ affine_local_closure_preimage_inclusion I y x) ≫ affine_local_closure_to_X I y := by
    rw [Category.assoc]
    exact (blowup_symmetry_composite I x y).symm
  have A : pullback.fst (blowup_chart_inclusion I x) (blowup_chart_inclusion I y) ≫ affine_local_closure_to_X I x
      = m ≫ (affine_local_closure_preimage_inclusion I x y ≫ affine_local_closure_to_X I x) :=
    (congrArg (fun t => t ≫ affine_local_closure_to_X I x) e1).symm.trans
      (Category.assoc m (affine_local_closure_preimage_inclusion I x y) (affine_local_closure_to_X I x))
  have B : pullback.snd (blowup_chart_inclusion I x) (blowup_chart_inclusion I y) ≫ affine_local_closure_to_X I y
      = m ≫ ((blowup_symmetry_morphism I x y ≫ affine_local_closure_preimage_inclusion I y x) ≫ affine_local_closure_to_X I y) :=
    (congrArg (fun t => t ≫ affine_local_closure_to_X I y) e2).symm.trans
      (Category.assoc m (blowup_symmetry_morphism I x y ≫ affine_local_closure_preimage_inclusion I y x) (affine_local_closure_to_X I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def blowup_morphism {X : Scheme.{u}} (I : X.IdealSheafData) :
    blowup_scheme I ⟶ X :=
  (blowup_glue_data I).openCover.glueMorphisms (fun i => affine_local_closure_to_X I i)
    (fun x y => pullback_inclusion_unique_map I x y)

private theorem blowup_projection_on_affine_chart {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : blowup_chart_inclusion I i ≫ blowup_morphism I = affine_local_closure_to_X I i :=
  (blowup_glue_data I).openCover.ι_glueMorphisms _ _ i

private theorem blowup_projection_base_on_chart {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : affine_local_closure_scheme I i) :
    (blowup_morphism I).base ((blowup_chart_inclusion I i).base v) = (affine_local_closure_to_X I i).base v := by
  rw [← base_composition_pointwise, blowup_projection_on_affine_chart]

private theorem blowup_covered_by_charts_ideal_sheaf_smooth_resolution_3 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : blowup_scheme I) (hp : (blowup_morphism I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(blowup_chart_inclusion I i).base := by
  obtain ⟨j, y, hy⟩ := blowup_covered_by_charts_ideal_sheaf_smooth_resolution_2 I p
  have h1 : (affine_local_closure_to_X I j).base y ∈ (i : X.Opens) := by
    rw [← blowup_projection_base_on_chart I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(affine_local_closure_preimage_inclusion I j i).base := by
    rw [affine_local_closure_preimage_inclusion_eq, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, boolean_component_weight⟩ := h2
  have hcb : (blowup_symmetry_morphism I j i ≫ affine_local_closure_preimage_inclusion I i j ≫ blowup_chart_inclusion I i).base v
      = (affine_local_closure_preimage_inclusion I j i ≫ blowup_chart_inclusion I j).base v := by
    rw [chart_inclusion_compat I j i]
  rw [base_composition_pointwise, base_composition_pointwise, base_composition_pointwise] at hcb
  refine ⟨(affine_local_closure_preimage_inclusion I i j).base ((blowup_symmetry_morphism I j i).base v), ?_⟩
  rw [hcb, boolean_component_weight]
  exact hy

private theorem blowup_local_uniqueness {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : locally_principal_ideal (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {embed_single_coord : P ⟶ affine_local_closure_scheme I x} {ay : P ⟶ affine_local_closure_scheme I y}
    (hax : embed_single_coord ≫ affine_local_closure_to_X I x = q) (hay : ay ≫ affine_local_closure_to_X I y = q) :
    embed_single_coord ≫ blowup_chart_inclusion I x = ay ≫ blowup_chart_inclusion I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : ideal_sheaf_closure_lift (blowup_map_factors_through_intersection I x y) q hq hxy ≫ blowup_map_to_scheme I x y = q :=
    ideal_sheaf_closure_lift_factors _ _ _ _
  have e1 : embed_single_coord = ideal_sheaf_closure_lift (blowup_map_factors_through_intersection I x y) q hq hxy ≫ affine_local_closure_preimage_inclusion I x y := by
    refine ideal_sheaf_closure_uniqueness (affine_local_closure_is_closure I x) q hq hx hax ?_
    rw [Category.assoc, ← blowup_map_to_scheme_eq, hb1]
  have e2 : ay = (ideal_sheaf_closure_lift (blowup_map_factors_through_intersection I x y) q hq hxy ≫ blowup_symmetry_morphism I x y)
      ≫ affine_local_closure_preimage_inclusion I y x := by
    refine ideal_sheaf_closure_uniqueness (affine_local_closure_is_closure I y) q hq hy hay ?_
    rw [Category.assoc, ← blowup_map_to_scheme_eq, Category.assoc, blowup_symmetry_composite, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← chart_inclusion_compat I x y]

private noncomputable def preimage_affine_open {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def preimage_inclusion_composed {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (preimage_affine_open g i).toScheme ⟶ X :=
  (preimage_affine_open g i).ι ≫ g

private theorem preimage_inclusion_composed_def {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    preimage_inclusion_composed g i = (preimage_affine_open g i).ι ≫ g := rfl

private theorem preimage_preserves_quasi_coherence {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) (i : X.affineOpens) :
    locally_principal_ideal (I.comap (preimage_inclusion_composed g i)) :=
  comap_condition_open_immersion I _ g hg

private theorem preimage_range_in_open {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(preimage_inclusion_composed g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [preimage_inclusion_composed_def, base_composition_pointwise]
  exact open_subset_inclusion_image (preimage_affine_open g i) p

private noncomputable def jacobian_alg_hom {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) (i : X.affineOpens) :
    (preimage_affine_open g i).toScheme ⟶ affine_local_closure_scheme I i :=
  ideal_sheaf_closure_lift (affine_local_closure_is_closure I i) (preimage_inclusion_composed g i) (preimage_preserves_quasi_coherence I g hg i)
    (preimage_range_in_open g i)

private theorem lift_composed_with_projection {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) (i : X.affineOpens) :
    jacobian_alg_hom I g hg i ≫ affine_local_closure_to_X I i = preimage_inclusion_composed g i :=
  ideal_sheaf_closure_lift_factors _ _ _ _

private noncomputable def pullback_open_cover_ideal_sheaf_smooth_resolution_4 {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (preimage_affine_open g i).toScheme)
    (fun i => (preimage_affine_open g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.exists_affine_open_containing_point_v2 (g.base w)
      have hw : w ∈ Set.range ⇑(preimage_affine_open g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, boolean_component_weight⟩ := hw
      exact ⟨i, v, boolean_component_weight⟩)

private theorem morphism_equal_on_cover {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (preimage_affine_open g i).ι ≫ a = (preimage_affine_open g i).ι ≫ b) : a = b := by
  refine (pullback_open_cover_ideal_sheaf_smooth_resolution_4 g).hom_ext a b (fun i => ?_)
  exact h i

private theorem blowup_gluing_cocycle {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ (jacobian_alg_hom I g hg x ≫ blowup_chart_inclusion I x)
      = pullback.snd (preimage_affine_open g x).ι (preimage_affine_open g y).ι
        ≫ (jacobian_alg_hom I g hg y ≫ blowup_chart_inclusion I y) := by
  have hxy : pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g x
      = pullback.snd (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g y := by
    rw [preimage_inclusion_composed_def, preimage_inclusion_composed_def, ← Category.assoc, ← Category.assoc, pullback.condition]
  have h_locally_principal_4 : locally_principal_ideal (I.comap
      (pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g x)) := by
    have h : pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g x
        = (pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ (preimage_affine_open g x).ι) ≫ g := by
      rw [preimage_inclusion_composed_def, Category.assoc]
    rw [h]
    exact comap_condition_open_immersion I _ g hg
  have hrx : Set.range ⇑(pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [base_composition_pointwise]
    exact preimage_range_in_open g x (Set.mem_range_self _)
  have hhy_2 : Set.range ⇑(pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [base_composition_pointwise]
    exact preimage_range_in_open g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine blowup_local_uniqueness I x y
    (pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ preimage_inclusion_composed g x) h_locally_principal_4 hrx hhy_2 ?_ ?_
  · rw [Category.assoc, lift_composed_with_projection]
  · rw [Category.assoc, lift_composed_with_projection, hxy]

private noncomputable def universal_property_blowup_lift {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) : W ⟶ blowup_scheme I :=
  (pullback_open_cover_ideal_sheaf_smooth_resolution_4 g).glueMorphisms (fun i => jacobian_alg_hom I g hg i ≫ blowup_chart_inclusion I i)
    (fun x y => blowup_gluing_cocycle I g hg x y)

private theorem ideal_sheaf_comap_local_compat {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) (i : X.affineOpens) :
    (preimage_affine_open g i).ι ≫ universal_property_blowup_lift I g hg = jacobian_alg_hom I g hg i ≫ blowup_chart_inclusion I i :=
  (pullback_open_cover_ideal_sheaf_smooth_resolution_4 g).ι_glueMorphisms _ _ i

private theorem ideal_sheaf_blowup_left_inverse {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) : universal_property_blowup_lift I g hg ≫ blowup_morphism I = g := by
  refine morphism_equal_on_cover g (universal_property_blowup_lift I g hg ≫ blowup_morphism I) g (fun i => ?_)
  rw [← Category.assoc, ideal_sheaf_comap_local_compat, Category.assoc, blowup_projection_on_affine_chart, lift_composed_with_projection,
    preimage_inclusion_composed_def]

private theorem ideal_sheaf_blowup_unique {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : locally_principal_ideal (I.comap g)) (b : W ⟶ blowup_scheme I)
    (hb : b ≫ blowup_morphism I = g) : b = universal_property_blowup_lift I g hg := by
  refine morphism_equal_on_cover g b (universal_property_blowup_lift I g hg) (fun i => ?_)
  rw [ideal_sheaf_comap_local_compat]
  have hr : Set.range ⇑((preimage_affine_open g i).ι ≫ b).base ⊆ Set.range ⇑(blowup_chart_inclusion I i).base := by
    rintro _ ⟨p, rfl⟩
    refine blowup_covered_by_charts_ideal_sheaf_smooth_resolution_3 I i _ ?_
    rw [← base_composition_pointwise, Category.assoc, hb]
    exact preimage_range_in_open g i (Set.mem_range_self p)
  have := blowup_chart_is_open_immersion I i
  have hc : IsOpenImmersion.lift (blowup_chart_inclusion I i) ((preimage_affine_open g i).ι ≫ b) hr ≫ blowup_chart_inclusion I i
      = (preimage_affine_open g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have norm_inv_two_complex_le_one : IsOpenImmersion.lift (blowup_chart_inclusion I i) ((preimage_affine_open g i).ι ≫ b) hr ≫ affine_local_closure_to_X I i
      = preimage_inclusion_composed g i := by
    rw [← blowup_projection_on_affine_chart I i, ← Category.assoc, hc, Category.assoc, hb, preimage_inclusion_composed_def]
  have hc3 : IsOpenImmersion.lift (blowup_chart_inclusion I i) ((preimage_affine_open g i).ι ≫ b) hr
      = jacobian_alg_hom I g hg i :=
    ideal_sheaf_closure_uniqueness (affine_local_closure_is_closure I i) (preimage_inclusion_composed g i) (preimage_preserves_quasi_coherence I g hg i)
      (preimage_range_in_open g i) norm_inv_two_complex_le_one (lift_composed_with_projection I g hg i)
  rw [← hc, hc3]

private theorem ideal_sheaf_blowup_exists {X : Scheme.{u}} (I : X.IdealSheafData) :
    normalized_blowup (blowup_morphism I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (blowup_chart_inclusion I i) := fun i =>
      blowup_chart_is_open_immersion I i
    refine locally_principal_ideal.normalized_blowup_local_check (I.comap (blowup_morphism I))
      (fun i => affine_local_closure_scheme I i) (fun i => blowup_chart_inclusion I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := blowup_covered_by_charts_ideal_sheaf_smooth_resolution_2 I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, blowup_projection_on_affine_chart]
      exact (affine_local_closure_is_closure I i).2.1
  · intro W g hg
    exact ⟨universal_property_blowup_lift I g hg, ideal_sheaf_blowup_left_inverse I g hg,
      fun b hb => ideal_sheaf_blowup_unique I g hg b hb⟩

theorem ideal_sheaf_blowup_existence (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), normalized_blowup π I :=
  ⟨blowup_scheme I, blowup_morphism I, ideal_sheaf_blowup_exists I⟩

noncomputable section

noncomputable def ideal_sheaf_blowup {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (ideal_sheaf_blowup_existence X I).choose

noncomputable def ideal_sheaf_blowup.proj {X : Scheme.{u}} (I : X.IdealSheafData) : ideal_sheaf_blowup I ⟶ X :=
  (ideal_sheaf_blowup_existence X I).choose_spec.choose

end

theorem ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property {X : Scheme.{u}} (I : X.IdealSheafData) :
    normalized_blowup (ideal_sheaf_blowup.proj I) I :=
  (ideal_sheaf_blowup_existence X I).choose_spec.choose_spec

end ideal_sheaf_smooth_resolution
