import Mathlib
import Background.filtration_morphism_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

namespace WittVectorDataStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : blowup_sequence X}

private theorem vanishing_ideal_support_eq_closed_smooth_locus_cover_resolution {Y : Scheme.{u}} (Z : Closeds ↥Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution {Y T : Scheme.{u}} (g : T ⟶ Y)
    [IsOpenImmersion g] (Z : Closeds ↥Y) (W : Closeds ↥T)
    (hW : (W : Set ↥T) = g.base ⁻¹' (Z : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g
      = Scheme.IdealSheafData.vanishingIdeal W := by
  have delta_bound_hypothesis : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap g := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.radical_ideal,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).support = W := by
    rw [Scheme.IdealSheafData.support_comap, vanishing_ideal_support_eq_closed_smooth_locus_cover_resolution]
    exact TopologicalSpace.Closeds.ext hW.symm
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, delta_bound_hypothesis]

private theorem unit_property_preserved_by_ring_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : is_standard_local_ring R n x) :
    is_standard_local_ring S n (fun i => e (x i)) := by
  unfold is_standard_local_ring at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · have hmax : Ideal.comap (e : R →+* S) (IsLocalRing.maximalIdeal S)
        = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (e : R →+* S) e.surjective)
    have hm : Ideal.map (e : R →+* S) (IsLocalRing.maximalIdeal R)
        = IsLocalRing.maximalIdeal S := by
      rw [← hmax]
      exact Ideal.map_comap_of_surjective (e : R →+* S) e.surjective _
    have h_zero_locus_prop : Ideal.span (Set.range fun i => e (x i))
        = Ideal.map (e : R →+* S) (Ideal.span (Set.range x)) := by
      rw [Ideal.map_span]
      congr 1
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [h_zero_locus_prop, h1, hm]
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem unit_property_transfer_along_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R) (y : Fin n → S)
    (hxy : ∀ i, e (x i) = y i) (h : is_standard_local_ring R n x) :
    is_standard_local_ring S n y := by
  have hy : y = fun i => e (x i) := (funext fun i => hxy i).symm
  subst hy
  exact unit_property_preserved_by_ring_equiv e n x h

private theorem inv_hom_surjective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨(CommRingCat.Hom.hom e.hom) a, ?_⟩
  simp

private theorem germ_eq_of_opposite_eq {T : Scheme.{u}} {U V : T.Opens}
    (h : Opposite.op U = Opposite.op V) (z : ↥T) (hz : z ∈ U) (hz' : z ∈ V) :
    T.presheaf.map (eqToHom h) ≫ T.presheaf.germ V z hz' = T.presheaf.germ U z hz := by
  have h' : U = V := congrArg Opposite.unop h
  subst h'
  simp

private theorem open_immersion_germ_stalk_compat {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_cond : g.base z ∈ (g ''ᵁ U : Y.Opens)) :
    (Scheme.Hom.appIso g U).inv ≫ Y.presheaf.germ (g ''ᵁ U) (g.base z) h_cond ≫
        Scheme.Hom.stalkMap g z = T.presheaf.germ U z hz := by
  have h1 : Y.presheaf.germ (g ''ᵁ U) (g.base z) h_cond ≫ Scheme.Hom.stalkMap g z
      = Scheme.Hom.app g (g ''ᵁ U) ≫ T.presheaf.germ (g ⁻¹ᵁ (g ''ᵁ U)) z h_cond :=
    Scheme.Hom.germ_stalkMap g (g ''ᵁ U) z h_cond
  rw [h1, ← Category.assoc]
  simp
  exact germ_eq_of_opposite_eq _ z hz h_cond

private theorem open_immersion_germ_stalk_compat_concrete {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_cond : g.base z ∈ (g ''ᵁ U : Y.Opens))
    (a : Γ(T, U)) :
    (ConcreteCategory.hom (Scheme.Hom.stalkMap g z))
        ((ConcreteCategory.hom (Y.presheaf.germ (g ''ᵁ U) (g.base z) h_cond))
          ((ConcreteCategory.hom (Scheme.Hom.appIso g U).inv) a))
      = (ConcreteCategory.hom (T.presheaf.germ U z hz)) a := by
  have h := congrArg (fun m : Γ(T, U) ⟶ T.presheaf.stalk z => (ConcreteCategory.hom m) a)
    (open_immersion_germ_stalk_compat g U z hz h_cond)
  simpa only [CommRingCat.comp_apply] using h

theorem closed_support_preimage_cover (d : WittVectorDataStructure k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover_map_smooth_locus_cover_resolution i).base ⁻¹'
        (s.top_stratum_inclusion.base ⁻¹' ((singular_locus_closed f : Closeds ↥X) : Set ↥X))
      = (d.seq i).top_stratum_inclusion.base ⁻¹'
        ((singular_locus_closed (d.cover.f i ≫ f) : Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have hcomp := d.cover_map_commutes i
  have group_action_jet_smoothness := d.closed_support_preimage_eq i
  ext x
  simp only [Set.mem_preimage]
  have hx : s.top_stratum_inclusion.base ((d.cover_map_smooth_locus_cover_resolution i).base x)
      = (d.cover.f i).base ((d.seq i).top_stratum_inclusion.base x) := by
    have h := congrArg (fun g : (d.seq i).top ⟶ X => g.base x) hcomp
    simpa using h
  rw [hx, ← Set.mem_preimage, group_action_jet_smoothness]

theorem closed_support_comap_cover (d : WittVectorDataStructure k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (vanishing_ideal_pullback s.top_stratum_inclusion (singular_locus_closed f)).comap (d.cover_map_smooth_locus_cover_resolution i)
      = vanishing_ideal_pullback (d.seq i).top_stratum_inclusion (singular_locus_closed (d.cover.f i ≫ f)) := by
  have h1 := d.closed_support_preimage_cover i
  unfold vanishing_ideal_pullback
  exact vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution (d.cover_map_smooth_locus_cover_resolution i) _ _ h1.symm

private theorem ideal_sheaf_data_local_to_global {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (H : ∀ y : ↥Y, ∃ (T : Scheme.{u}) (g : T ⟶ Y) (_ : IsOpenImmersion g) (z : ↥T),
      g.base z = y ∧ is_regular_embedding (I.comap g)) : is_regular_embedding I := by
  intro y
  obtain ⟨T, g, hg, z, hzy, h_witness_128⟩ := H y
  subst hzy
  have := hg
  obtain ⟨hreg, U, h_mem_u, n, F, J, embed_extended_into_augmented, fiber_product_construction⟩ := h_witness_128 z
  have : IsRegularLocalRing ↑(T.presheaf.stalk z) := hreg
  obtain ⟨E, hE⟩ : ∃ E : (↑(Y.presheaf.stalk (g.base z)) : Type u) ≃+* ↑(T.presheaf.stalk z),
      ∀ x, E x = (ConcreteCategory.hom (Scheme.Hom.stalkMap g z)) x :=
    ⟨(asIso (Scheme.Hom.stalkMap g z)).commRingCatIsoToRingEquiv, fun _ => rfl⟩
  have h_cond : g.base z ∈ (g ''ᵁ (U : T.Opens) : Y.Opens) := ⟨z, h_mem_u, rfl⟩
  have h_affine_open_4 : IsAffineOpen (g ''ᵁ (U : T.Opens)) :=
    (U.2 : IsAffineOpen (U : T.Opens)).image_of_isOpenImmersion g
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) :=
    inv_hom_surjective (Scheme.Hom.appIso g (U : T.Opens))
  refine ⟨IsRegularLocalRing.of_ringEquiv E.symm,
    ⟨g ''ᵁ (U : T.Opens), h_affine_open_4⟩, h_cond, n,
    fun i => (ConcreteCategory.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i), J, ?_, ?_⟩
  · refine unit_property_transfer_along_equiv E.symm n _ _ ?_ embed_extended_into_augmented
    intro i
    have germ_eq_f := open_immersion_germ_stalk_compat_concrete g (U : T.Opens) z h_mem_u h_cond (F i)
    rw [← hE] at germ_eq_f
    rw [← germ_eq_f, E.symm_apply_apply]
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I g U
    rw [fiber_product_construction] at h1
    have h2 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.span {∏ i ∈ J, F i})
        = Ideal.span {∏ i ∈ J,
            (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i)} := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
    have h3 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
          (I.ideal ⟨g ''ᵁ (U : T.Opens), h_affine_open_4⟩))
        = I.ideal ⟨g ''ᵁ (U : T.Opens), h_affine_open_4⟩ :=
      Ideal.map_comap_of_surjective _ hsurj _
    exact (h3.symm.trans
      (congrArg (Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv))
        h1.symm)).trans h2

theorem singular_locus_regular_embedding (d : WittVectorDataStructure k f s) [LocallyOfFinitePresentation f] :
    is_regular_embedding (vanishing_ideal_pullback s.top_stratum_inclusion (singular_locus_closed f)) := by
  refine ideal_sheaf_data_local_to_global _ ?_
  intro y
  obtain ⟨i, z, hz⟩ := d.cover_map_surjective_on_points y
  refine ⟨(d.seq i).top, d.cover_map_smooth_locus_cover_resolution i, inferInstance, z, hz, ?_⟩
  rw [d.closed_support_comap_cover i]
  exact (d.top_is_zero_or_one i).2.2.2.2.2

end WittVectorDataStructure

end ideal_sheaf_smooth_resolution
