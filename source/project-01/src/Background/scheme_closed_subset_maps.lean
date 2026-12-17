import Mathlib
import Background.scheme_ideal_coprod
import Background.coproduct_injection_topology
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def comap_closed_subset {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    TopologicalSpace.Closeds X' :=
  ⟨f.base ⁻¹' (S : Set X), S.isClosed.preimage f.continuous⟩

theorem comap_closed_subset_coe {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    (comap_closed_subset f S : Set X') = f.base ⁻¹' (S : Set X) := rfl

theorem comap_closed_subset_vanishing_ideal {X X' : Scheme.{u}} (f : X' ⟶ X)
    (S : TopologicalSpace.Closeds X) :
    vanishing_ideal_pullback f S = Scheme.IdealSheafData.vanishingIdeal (comap_closed_subset f S) := rfl

private theorem vanishing_ideal_support_eq_closed_ideal_sheaf_smooth_resolution {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem radical_preserved_under_bijective_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Bijective φ) {I : Ideal R} (hI : I.radical = I) :
    (Ideal.map φ I).radical = Ideal.map φ I := by
  refine le_antisymm ?_ Ideal.le_radical
  intro y hy
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hy
  obtain ⟨z, rfl⟩ := hφ.2 y
  rw [← map_pow] at hm
  obtain ⟨w, hw, exists_lift_with_decomposition⟩ := (Ideal.mem_map_iff_of_surjective φ hφ.2).mp hm
  have hz : z ^ m ∈ I := by
    have hwz : w = z ^ m := hφ.1 exists_lift_with_decomposition
    rwa [hwz] at hw
  have hzI : z ∈ I := by
    rw [← hI]
    exact Ideal.mem_radical_iff.mpr ⟨m, hz⟩
  exact Ideal.mem_map_of_mem _ hzI

private theorem principal_ideal_split_retraction {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (ψ : S →+* R) (hψφ : ∀ r, ψ (φ r) = r) (I : Ideal R) (b : S)
    (hb : Ideal.map φ I = Ideal.span {b}) : I = Ideal.span {ψ b} := by
  have h2 : Ideal.map ψ (Ideal.map φ I) = I := by
    rw [Ideal.map_map, show ψ.comp φ = RingHom.id R from RingHom.ext hψφ, Ideal.map_id]
  rw [← h2, hb, Ideal.map_span, Set.image_singleton]

private theorem local_ring_property_transport {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (v : Fin n → R) (w : Fin n → S)
    (hvw : ∀ i, e (v i) = w i) (ratio_le_sum_cross : is_standard_local_ring R n v) :
    is_standard_local_ring S n w := by
  have h1 := ratio_le_sum_cross.1
  have h2 := ratio_le_sum_cross.2
  refine ⟨?_, ?_⟩
  · have hw : w = fun i => (e : R →+* S) (v i) := funext fun i => (hvw i).symm
    rw [hw, show (Set.range fun i => (e : R →+* S) (v i)) = (e : R →+* S) '' Set.range v from
      Set.range_comp _ _, ← Ideal.map_span, h1]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem open_immersion_appLE_is_iso {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (U : X.Opens)
    (e : U ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ U)) :
    IsIso (h.appLE (h ''ᵁ U) U e) := by
  rw [show h.appLE (h ''ᵁ U) U e = (h.appIso U).hom from (Scheme.Hom.appIso_hom' h U).symm]
  infer_instance

private theorem scheme_germ_presheaf_computation {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ (TopologicalSpace.Opens.map f.base).obj U) (x : X) (hx : x ∈ V)
    (hfx : f.base x ∈ U) (s : Γ(Y, U)) :
    f.stalkMap x (Y.presheaf.germ U (f.base x) hfx s)
      = X.presheaf.germ V x hx (f.appLE U V e s) := by
  have key : Y.presheaf.germ U (f.base x) hfx ≫ f.stalkMap x
      = f.app U ≫ X.presheaf.germ ((TopologicalSpace.Opens.map f.base).obj U) x hfx := by
    simp
  have graded_eigenvector_fixed : f.stalkMap x (Y.presheaf.germ U (f.base x) hfx s)
      = X.presheaf.germ ((TopologicalSpace.Opens.map f.base).obj U) x hfx (f.app U s) := by
    rw [← CommRingCat.comp_apply, key, CommRingCat.comp_apply]
  have h1 : f.appLE U V e s = X.presheaf.map (homOfLE e).op (f.app U s) := rfl
  rw [graded_eigenvector_fixed, h1, TopCat.Presheaf.germ_res_apply]

private theorem radical_comap_open_immersion {X' Y' : Scheme.{u}} (h : X' ⟶ Y') [IsOpenImmersion h]
    (I : Y'.IdealSheafData) (hI : I.radical = I) (V : X'.affineOpens) :
    ((I.comap h).ideal V).radical = (I.comap h).ideal V := by
  have hU : IsAffineOpen (h ''ᵁ V.1) := V.2.image_of_isOpenImmersion h
  have he : V.1 ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ V.1) :=
    le_of_eq (Scheme.Hom.preimage_image_eq h V.1).symm
  have : IsIso (h.appLE (h ''ᵁ V.1) V.1 he) := open_immersion_appLE_is_iso h V.1 he
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I h ⟨h ''ᵁ V.1, hU⟩ V he]
  refine radical_preserved_under_bijective_map _
    (ConcreteCategory.bijective_of_isIso (h.appLE (h ''ᵁ V.1) V.1 he)) ?_
  rw [← Scheme.IdealSheafData.radical_ideal, hI]

theorem vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution {X' Y' : Scheme.{u}} (h : X' ⟶ Y')
    [IsOpenImmersion h] (Z : TopologicalSpace.Closeds Y') :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = Scheme.IdealSheafData.vanishingIdeal (comap_closed_subset h Z) := by
  have h_radical_vanishing : (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, vanishing_ideal_support_eq_closed_ideal_sheaf_smooth_resolution]
  have delta_bound_hypothesis : ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap h := by
    refine Scheme.IdealSheafData.ext (funext fun V => ?_)
    rw [Scheme.IdealSheafData.radical_ideal]
    exact radical_comap_open_immersion h _ h_radical_vanishing V
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).support
      = comap_closed_subset h Z := by
    refine SetLike.ext fun x => ?_
    simp only [Scheme.IdealSheafData.comap_support_iff]
    exact Iff.rfl
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).radical := delta_bound_hypothesis.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).support := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support]
    _ = Scheme.IdealSheafData.vanishingIdeal (comap_closed_subset h Z) := by rw [hsupp]

theorem vanishing_ideal_comap_preimage_closed {X' Y' : Scheme.{u}} (h : X' ⟶ Y')
    [IsOpenImmersion h] (Z : TopologicalSpace.Closeds Y') (Z' : TopologicalSpace.Closeds X')
    (hZ' : (Z' : Set X') = h.base ⁻¹' (Z : Set Y')) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = Scheme.IdealSheafData.vanishingIdeal Z' := by
  have h1 : comap_closed_subset h Z = Z' := SetLike.ext' (by rw [comap_closed_subset_coe, hZ'])
  rw [vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution, h1]

theorem principal_ideal_local_characterization {X' Y' : Scheme.{u}} (h : X' ⟶ Y') [IsOpenImmersion h]
    (E : Y'.IdealSheafData) (hE : is_regular_embedding (E.comap h)) (x : X') :
    IsRegularLocalRing (Y'.presheaf.stalk (h.base x)) ∧
      ∃ (U : Y'.affineOpens) (hy : h.base x ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y', U.1))
        (J : Finset (Fin n)),
        is_standard_local_ring (Y'.presheaf.stalk (h.base x)) n
            (fun i => Y'.presheaf.germ U.1 (h.base x) hy (f i)) ∧
          E.ideal U = Ideal.span {∏ i ∈ J, f i} := by
  obtain ⟨hreg, U', hx, n, g, J, h_reg_bound, h_ideal_vanishes⟩ := hE x
  have : IsRegularLocalRing (X'.presheaf.stalk x) := hreg
  have hU : IsAffineOpen (h ''ᵁ U'.1) := U'.2.image_of_isOpenImmersion h
  have he : U'.1 ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ U'.1) :=
    le_of_eq (Scheme.Hom.preimage_image_eq h U'.1).symm
  have hy : h.base x ∈ h ''ᵁ U'.1 := ⟨x, hx, rfl⟩
  have : IsIso (h.appLE (h ''ᵁ U'.1) U'.1 he) := open_immersion_appLE_is_iso h U'.1 he
  have : IsIso (h.stalkMap x) := inferInstance
  let ε : Γ(Y', h ''ᵁ U'.1) ≃+* Γ(X', U'.1) :=
    (asIso (h.appLE (h ''ᵁ U'.1) U'.1 he)).commRingCatIsoToRingEquiv
  let τ : Y'.presheaf.stalk (h.base x) ≃+* X'.presheaf.stalk x :=
    (asIso (h.stalkMap x)).commRingCatIsoToRingEquiv
  have germ_eq_f : ∀ i, τ (Y'.presheaf.germ (h ''ᵁ U'.1) (h.base x) hy (ε.symm (g i)))
      = X'.presheaf.germ U'.1 x hx (g i) := by
    intro i
    have h1 := scheme_germ_presheaf_computation h (h ''ᵁ U'.1) U'.1 he x hx hy (ε.symm (g i))
    have h2 : (h.appLE (h ''ᵁ U'.1) U'.1 he) (ε.symm (g i)) = g i := ε.apply_symm_apply (g i)
    rw [h2] at h1
    exact h1
  refine ⟨IsRegularLocalRing.of_ringEquiv τ.symm, ⟨h ''ᵁ U'.1, hU⟩, hy, n,
    fun i => ε.symm (g i), J, ?_, ?_⟩
  · refine local_ring_property_transport τ.symm n
      (fun i => X'.presheaf.germ U'.1 x hx (g i))
      (fun i => Y'.presheaf.germ (h ''ᵁ U'.1) (h.base x) hy (ε.symm (g i))) ?_ h_reg_bound
    intro i
    rw [← germ_eq_f i, τ.symm_apply_apply]
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict E h ⟨h ''ᵁ U'.1, hU⟩ U' he
    rw [h_ideal_vanishes] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    have H_product_rule : (ε.symm : Γ(X', U'.1) →+* Γ(Y', h ''ᵁ U'.1)) (∏ i ∈ J, g i)
        = ∏ i ∈ J, ε.symm (g i) := map_prod _ _ _
    rw [principal_ideal_split_retraction ((h.appLE (h ''ᵁ U'.1) U'.1 he).hom)
      (ε.symm : Γ(X', U'.1) →+* Γ(Y', h ''ᵁ U'.1)) (fun r => ε.symm_apply_apply r)
      (E.ideal ⟨h ''ᵁ U'.1, hU⟩) (∏ i ∈ J, g i) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.symm, H_product_rule]

theorem vanishing_ideal_composition {A B Z : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ Z)
    (W : TopologicalSpace.Closeds Z) :
    vanishing_ideal_pullback (g ≫ f) W
      = Scheme.IdealSheafData.vanishingIdeal (comap_closed_subset g (comap_closed_subset f W)) := by
  have h : comap_closed_subset (g ≫ f) W = comap_closed_subset g (comap_closed_subset f W) := by
    apply SetLike.ext'
    show (g ≫ f).base ⁻¹' (W : Set Z) = g.base ⁻¹' (f.base ⁻¹' (W : Set Z))
    ext p
    simp
  rw [comap_closed_subset_vanishing_ideal, h]

theorem vanishing_ideal_comap_open_immersion_comp {A B Z : Scheme.{u}} (h : A ⟶ B)
    [IsOpenImmersion h] (f : B ⟶ Z) (W : TopologicalSpace.Closeds Z) :
    (vanishing_ideal_pullback f W).comap h = vanishing_ideal_pullback (h ≫ f) W := by
  rw [comap_closed_subset_vanishing_ideal, vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution,
    vanishing_ideal_composition]

theorem vanishing_ideal_radical_characterization {T Y : Scheme.{u}} (f : T ⟶ Y)
    (W : TopologicalSpace.Closeds Y) (J : T.IdealSheafData)
    (left_kernel_of_one_minus_eps : (J.support : Set T) = f.base ⁻¹' (W : Set Y)) :
    vanishing_ideal_pullback f W = J.radical := by
  have h : J.support = comap_closed_subset f W := SetLike.ext' left_kernel_of_one_minus_eps
  rw [comap_closed_subset_vanishing_ideal, ← h,
    Scheme.IdealSheafData.vanishingIdeal_support]

theorem is_regular_embedding.local_property_local_check_open_cover {X : Scheme.{u}} (D : X.IdealSheafData) {ι : Type v}
    (Y : ι → Scheme.{u}) (p : ∀ i, Y i ⟶ X) (hp : ∀ i, IsOpenImmersion (p i))
    (hsurj : ∀ x : X, ∃ (i : ι) (y : Y i), (p i).base y = x)
    (hD : ∀ i, is_regular_embedding (D.comap (p i))) : is_regular_embedding D := by
  intro x
  obtain ⟨i, y, hy⟩ := hsurj x
  subst hy
  have := hp i
  exact principal_ideal_local_characterization (p i) D (hD i) y

theorem is_regular_embedding.local_property_coprod_gluing {A B Z : Scheme.{u}} (g : (A ⨿ B) ⟶ Z)
    (W : TopologicalSpace.Closeds Z)
    (hA : is_regular_embedding (vanishing_ideal_pullback ((coprod.inl : A ⟶ A ⨿ B) ≫ g) W))
    (hB : is_regular_embedding (vanishing_ideal_pullback ((coprod.inr : B ⟶ A ⨿ B) ≫ g) W)) :
    is_regular_embedding (vanishing_ideal_pullback g W) := by
  intro z
  by_cases hz : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, rfl⟩ := hz
    have h1 : (vanishing_ideal_pullback g W).comap (coprod.inl : A ⟶ A ⨿ B)
        = vanishing_ideal_pullback ((coprod.inl : A ⟶ A ⨿ B) ≫ g) W :=
      vanishing_ideal_comap_open_immersion_comp _ g W
    refine principal_ideal_local_characterization (coprod.inl : A ⟶ A ⨿ B) (vanishing_ideal_pullback g W) ?_ a
    rw [h1]
    exact hA
  · have hz' : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [coprod_inr_range_compl_inl_range]
      exact hz
    obtain ⟨b, rfl⟩ := hz'
    have h1 : (vanishing_ideal_pullback g W).comap (coprod.inr : B ⟶ A ⨿ B)
        = vanishing_ideal_pullback ((coprod.inr : B ⟶ A ⨿ B) ≫ g) W :=
      vanishing_ideal_comap_open_immersion_comp _ g W
    refine principal_ideal_local_characterization (coprod.inr : B ⟶ A ⨿ B) (vanishing_ideal_pullback g W) ?_ b
    rw [h1]
    exact hB

end ideal_sheaf_smooth_resolution
