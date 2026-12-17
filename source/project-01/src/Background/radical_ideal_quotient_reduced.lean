import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.toric_affine_patch_morphism
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_order_bound
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_valuation
import Background.vanishing_ideal_sheaf

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer

private theorem ideal_sheaf_le_pointwise {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : ∀ V : X.affineOpens, I.ideal V ≤ J.ideal V) : I ≤ J := h

private theorem ring_iso_injective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Injective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.injective

private theorem iso_ring_hom_surjective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.surjective

private theorem iso_ring_hom_ker_le_ideal {A B : CommRingCat.{u}} (e : A ≅ B) (I : Ideal A) :
    RingHom.ker e.hom.hom ≤ I := by
  intro x hx
  have hx0 : e.hom.hom x = e.hom.hom 0 := by
    simpa [RingHom.mem_ker] using hx
  have hz : x = 0 := ring_iso_injective e hx0
  simp [hz]

private theorem quotient_by_radical_ideal_is_reduced {R : Type u} [CommRing R] (I : Ideal R)
    (h : I.radical = I) : _root_.IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_eq_iff.mp h)

private theorem localization_preserves_reduced {R S : Type u} [CommRing R] [CommRing S]
    (alg : Algebra R S) (M : Submonoid R) (hloc : @IsLocalization R _ M S _ alg)
    (h_main_bound_3 : _root_.IsReduced R) : _root_.IsReduced S :=
  @isReduced_localizationPreserves R _ M S _ alg hloc h_main_bound_3

private theorem vanishing_ideal_is_radical {R : Type u} [CommRing R]
    (t : Set (PrimeSpectrum R)) :
    (PrimeSpectrum.vanishingIdeal t).radical = PrimeSpectrum.vanishingIdeal t :=
  (PrimeSpectrum.isRadical_vanishingIdeal t).radical

private theorem radical_ideal_sheaf_data_gives_reduced_subscheme {X : Scheme.{u}} (J : X.IdealSheafData)
    (left_kernel_of_one_minus_eps : ∀ U : X.affineOpens, (J.ideal U).radical = J.ideal U) :
    AlgebraicGeometry.IsReduced J.subscheme := by
  have hst : ∀ y : ↥(J.subscheme), _root_.IsReduced ↑((J.subscheme).presheaf.stalk y) := by
    intro y
    obtain ⟨U, hyU, hU⟩ :=
      AlgebraicGeometry.Scheme.exists_affine_open_containing_point_basic (J.subschemeι.base y)
    have hV : IsAffineOpen (J.subschemeι ⁻¹ᵁ U) := hU.preimage J.subschemeι
    have hy : y ∈ J.subschemeι ⁻¹ᵁ U := hyU
    have quotient_is_reduced : _root_.IsReduced (↑Γ(X, U) ⧸ J.ideal ⟨U, hU⟩) :=
      quotient_by_radical_ideal_is_reduced _ (left_kernel_of_one_minus_eps ⟨U, hU⟩)
    have cone_witt_cond : _root_.IsReduced ↑Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) := by
      refine ⟨fun z hz => ?_⟩
      obtain ⟨n, hn⟩ := hz
      apply ring_iso_injective (J.subschemeObjIso ⟨U, hU⟩)
      rw [map_zero]
      refine quotient_is_reduced.eq_zero _ ⟨n, ?_⟩
      rw [← map_pow, hn, map_zero]
    show _root_.IsReduced
      ↑((J.subscheme).presheaf.stalk ((⟨y, hy⟩ : ↥(J.subschemeι ⁻¹ᵁ U)) : ↥(J.subscheme)))
    exact localization_preserves_reduced _ (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (hV.isLocalization_stalk ⟨y, hy⟩) cone_witt_cond
  have := hst
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk _

private theorem vanishing_ideal_subscheme_is_reduced {X : Scheme.{u}} (Z : Closeds ↥X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  refine radical_ideal_sheaf_data_gives_reduced_subscheme _ (fun U => ?_)
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact vanishing_ideal_is_radical _

private theorem vanishing_ideal_support_equals_closed_set {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem vanishing_ideal_is_radical_sheaf {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact Scheme.IdealSheafData.gc.u_l_u_eq_u Z

private theorem support_subset_implies_le_vanishing {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have h' : Z ≤ I.support := h
  exact (Scheme.IdealSheafData.gc I Z).mp h'

private theorem open_immersion_comap_preserves_radical {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (hI : I.radical = I) :
    (I.comap f).radical = I.comap f := by
  refine le_antisymm (ideal_sheaf_le_pointwise ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have hV : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) := fun x hx => ⟨x, hx, rfl⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I f
    ⟨f ''ᵁ (V : X.Opens), hV⟩ V e
  have hiso : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e
      = (f.appIso (V : X.Opens)).hom := (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  have hsurj : Function.Surjective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
    rw [hiso]; exact iso_ring_hom_surjective _
  have existence_of_differentiable_determinant_function : RingHom.ker (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom
      ≤ I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [hiso]; exact iso_ring_hom_ker_le_ideal _ _
  have ideal_radical : (I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩).radical
      = I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [← Scheme.IdealSheafData.radical_ideal, hI]
  have hrw : ((I.comap f).ideal V).radical = (I.comap f).ideal V := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← Ideal.map_radical_of_surjective hsurj existence_of_differentiable_determinant_function, ideal_radical]
  exact le_of_eq ((Scheme.IdealSheafData.radical_ideal (I.comap f) V).trans hrw)

private theorem affine_hom_kernel_radical_for_reduced_source {A B : Scheme.{u}} (g : A ⟶ B)
    [AlgebraicGeometry.IsAffineHom g] [AlgebraicGeometry.IsReduced A] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm (ideal_sheaf_le_pointwise ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have key : ∀ y : Γ(B, (V : B.Opens)), y ∈ (Scheme.Hom.ker g).ideal V ↔
      (Scheme.Hom.app g (V : B.Opens)).hom y = 0 := by
    intro y
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    simp [Scheme.IdealSheafData.ideal_bot, Ideal.mem_comap, Pi.bot_apply, Submodule.mem_bot]
  rw [Scheme.IdealSheafData.radical_ideal]
  intro y hy
  obtain ⟨n, hn⟩ := hy
  refine (key y).2 ?_
  have : _root_.IsReduced Γ(A, g ⁻¹ᵁ (V : B.Opens)) := inferInstance
  refine IsNilpotent.eq_zero ⟨n, ?_⟩
  rw [← map_pow]
  exact (key _).1 hn

private theorem subscheme_inclusion_pullback_is_iso {X : Scheme.{u}} (H J : X.IdealSheafData)
    (h : H ≤ J) : IsIso (Limits.pullback.snd H.subschemeι J.subschemeι) := by
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker H.subschemeι ≤ Scheme.Hom.ker J.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact h
  have term_jfetpw : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι existence_of_differentiable_determinant_function
      ≫ H.subschemeι = J.subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ existence_of_differentiable_determinant_function
  have h_nilpotent_5 : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι existence_of_differentiable_determinant_function
      ≫ H.subschemeι = 𝟙 J.subscheme ≫ J.subschemeι := by
    rw [term_jfetpw, Category.id_comp]
  refine ⟨Limits.pullback.lift _ _ h_nilpotent_5, ?_, Limits.pullback.lift_snd _ _ h_nilpotent_5⟩
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
    have hmono : Mono H.subschemeι := inferInstance
    apply hmono.right_cancellation
    rw [Category.assoc, term_jfetpw, Limits.pullback.condition]
  · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id, Category.id_comp]

private theorem vanishing_ideal_comap_subscheme {X : Scheme.{u}} (H : X.IdealSheafData)
    (Z : Closeds ↥X) (h_restricted_prod : (Z : Set ↥X) ⊆ (H.support : Set ↥X))
    (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = H.subschemeι.base ⁻¹' (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have h_main_bound_3 : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := vanishing_ideal_subscheme_is_reduced Z
  have h_height_nonneg_5 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z :=
    support_subset_implies_le_vanishing H Z h_restricted_prod
  have : IsIso (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    subscheme_inclusion_pullback_is_iso H _ h_height_nonneg_5
  have : AlgebraicGeometry.IsOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) := inferInstance
  have : AlgebraicGeometry.IsReduced (Limits.pullback H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have delta_bound_hypothesis : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι :=
    affine_hom_kernel_radical_for_reduced_source (Limits.pullback.fst H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑H.subschemeι ⁻¹'
      ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set ↥X) = (S : Set ↥(H.subscheme))
    rw [vanishing_ideal_support_equals_closed_set, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical := delta_bound_hypothesis.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

private theorem vanishing_ideal_comap_open_support_preimage {W : Scheme.{u}} (U : W.Opens) (T : Closeds ↥W) :
    ((((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) : Set ↥(U.toScheme))
      = U.ι.base ⁻¹' (T : Set ↥W) := by
  rw [Scheme.IdealSheafData.support_comap]
  show ⇑U.ι ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥W)
    = ⇑U.ι ⁻¹' (T : Set ↥W)
  rw [vanishing_ideal_support_equals_closed_set]

private theorem vanishing_ideal_comap_open_is_vanishing_ideal_of_support {W : Scheme.{u}} (U : W.Opens)
    (T : Closeds ↥W) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
      = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  exact (open_immersion_comap_preserves_radical U.ι _ (vanishing_ideal_is_radical_sheaf T)).symm

private theorem ideal_sheaf_le_vanishing_ideal_comap {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W)
    (mult_eval_graded_ideal : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    H ≤ (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι := by
  rw [vanishing_ideal_comap_open_is_vanishing_ideal_of_support U T]
  refine support_subset_implies_le_vanishing H _ ?_
  rw [vanishing_ideal_comap_open_support_preimage]
  exact mult_eval_graded_ideal

private theorem vanishing_ideal_comap_eq_on_subscheme {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (mult_eval_graded_ideal : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  rw [vanishing_ideal_comap_open_is_vanishing_ideal_of_support U T]
  refine vanishing_ideal_comap_subscheme H _ ?_ S ?_
  · rw [vanishing_ideal_comap_open_support_preimage]
    exact mult_eval_graded_ideal
  · rw [hS, vanishing_ideal_comap_open_support_preimage, ← Set.preimage_comp]
    rfl

private theorem comap_subscheme_is_pullback_iso {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ∃ α : (I.comap f).subscheme ⟶ Limits.pullback f I.subschemeι,
      IsIso α ∧ α ≫ Limits.pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
  ⟨(I.comapIso f).hom, inferInstance, Scheme.IdealSheafData.comapIso_hom_fst I f⟩

private theorem smooth_comap_subscheme_composition {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (g : Y ⟶ S)
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (I.subschemeι ≫ g))
    (hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  obtain ⟨α, hα, h_pullback_iso⟩ := comap_subscheme_is_pullback_iso f I
  have key : (I.comap f).subschemeι ≫ f ≫ g
      = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by
    calc (I.comap f).subschemeι ≫ f ≫ g
        = (α ≫ Limits.pullback.fst f I.subschemeι) ≫ f ≫ g := by rw [h_pullback_iso]
      _ = α ≫ ((Limits.pullback.fst f I.subschemeι ≫ f) ≫ g) := by simp
      _ = α ≫ ((Limits.pullback.snd f I.subschemeι ≫ I.subschemeι) ≫ g) := by
            rw [Limits.pullback.condition]
      _ = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by simp
  rw [key]
  have := hα
  have := eval_homogeneous_scaling_integral_nullstellensatz
  have := hsnd
  infer_instance

private theorem point_in_irreducible_component (α : Type u) [TopologicalSpace α] (x : α) :
    ∃ C ∈ irreducibleComponents α, x ∈ C :=
  ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
    mem_irreducibleComponent⟩

theorem vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (T : Closeds ↥Y) (S : Closeds ↥X)
    (hS : (S : Set ↥X) = f.base ⁻¹' (T : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap f =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have delta_bound_hypothesis := open_immersion_comap_preserves_radical f
    (Scheme.IdealSheafData.vanishingIdeal T) (vanishing_ideal_is_radical_sheaf T)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal T).comap f).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑f ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥Y) = (S : Set ↥X)
    rw [vanishing_ideal_support_equals_closed_set, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal T).comap f
      = ((Scheme.IdealSheafData.vanishingIdeal T).comap f).radical := delta_bound_hypothesis.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap f).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

theorem comap_subscheme_ideal_is_bot_open_immersion_smooth_transfer (X : Scheme.{u}) (I : X.IdealSheafData) :
    I.comap I.subschemeι = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h := Scheme.IdealSheafData.comap_map_le (⊥ : (I.subscheme).IdealSheafData) I.subschemeι
  rwa [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h

theorem vanishing_ideal_compatibility_restated : vanishing_ideal_compatibility.{u} := by
  intro W N U H T S x hS mult_eval_graded_ideal hN
  simp only [vanishing_ideal_spec] at hN ⊢
  obtain ⟨V, hxV, prime_spec⟩ := (ideal_sheaf_agree_at_point_iff _ _ _).1 hN
  have hrange : Set.range ⇑(((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι)
      ⊆ Set.range ⇑V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    have hy : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι y
        ∈ (((H.subschemeι ≫ U.ι) ⁻¹ᵁ V : (H.subscheme).Opens) : Set ↥(H.subscheme)) := by
      rw [← Scheme.Opens.range_ι ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V)]
      exact ⟨y, rfl⟩
    exact hy
  obtain ⟨g, hg⟩ : ∃ g : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).toScheme ⟶ V.toScheme,
      g ≫ V.ι = ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.lift V.ι _ hrange,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hrange⟩
  refine (ideal_sheaf_agree_at_point_iff _ _ _).2 ⟨(H.subschemeι ≫ U.ι) ⁻¹ᵁ V, hxV, ?_⟩
  have e : ∀ I : W.IdealSheafData,
      ((I.comap U.ι).comap H.subschemeι).comap ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι
        = (I.comap V.ι).comap g := by
    intro I
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      ← hg, ← Scheme.IdealSheafData.comap_comp]
  rw [e N, prime_spec, ← e, vanishing_ideal_comap_eq_on_subscheme U H T S hS mult_eval_graded_ideal]

theorem smooth_eq_subscheme_composition {X S : Scheme.{u}} (f : X ⟶ S) {K K' : X.IdealSheafData}
    (h : K = K') (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (K'.subschemeι ≫ f)) :
    AlgebraicGeometry.Smooth (K.subschemeι ≫ f) := by
  subst h
  exact eval_homogeneous_scaling_integral_nullstellensatz

theorem smooth_comap_open_immersion {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (g : Y ⟶ S)
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (I.subschemeι ≫ g)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  have : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι) := inferInstance
  exact smooth_comap_subscheme_composition f I g eval_homogeneous_scaling_integral_nullstellensatz inferInstance

theorem smooth_vanishing_ideal_subscheme_chain {k : Type u} [Field k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (_hH : ideal_sheaf_smooth_resolution.ideal_sheaf_smooth_over_field (U.ι ≫ p) H)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (mult_eval_graded_ideal : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hT : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ H.subschemeι ≫ U.ι ≫ p) := by
  have spectrum_map_comp_4 := vanishing_ideal_comap_eq_on_subscheme U H T S hS mult_eval_graded_ideal
  refine smooth_eq_subscheme_composition (H.subschemeι ≫ U.ι ≫ p) spectrum_map_comp_4.symm ?_
  have left_kernel_of_one_minus_eps : AlgebraicGeometry.Smooth
      (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι ≫ U.ι ≫ p) :=
    smooth_comap_open_immersion U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT
  have : IsIso (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) :=
    subscheme_inclusion_pullback_is_iso H _ (ideal_sheaf_le_vanishing_ideal_comap U H T mult_eval_graded_ideal)
  have hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) := inferInstance
  exact smooth_comap_subscheme_composition H.subschemeι
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) (U.ι ≫ p) left_kernel_of_one_minus_eps hsnd

theorem vanishing_ideal_value_one_on_component {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (T : Closeds ↥W)
    (h_irreducible_6 : IsIrreducible (T : Set ↥W))
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p))
    (hcomp : ∀ C ∈ irreducibleComponents ↥W, ¬ C ⊆ (T : Set ↥W))
    (x : ↥W) (hx : x ∈ (T : Set ↥W)) :
    ideal_sheaf_smooth_resolution.ideal_sheaf_order (Scheme.IdealSheafData.vanishingIdeal T) x = 1 := by
  have hp' : AlgebraicGeometry.Smooth p := hp
  have h_smooth_frac : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p) := eval_homogeneous_scaling_integral_nullstellensatz
  have h_coeff_bounded_3 : (Scheme.IdealSheafData.vanishingIdeal T).support = T :=
    vanishing_ideal_support_equals_closed_set T
  have h_is_integral_27 : x ∈ (Scheme.IdealSheafData.vanishingIdeal T).support := by
    rw [h_coeff_bounded_3]; exact hx
  obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
    ideal_sheaf_smooth_resolution.smooth_ideal_sheaf_local_generator p
      (Scheme.IdealSheafData.vanishingIdeal T) x h_is_integral_27
  rcases S.eq_empty_or_nonempty with h_house_bound_11 | ⟨j, hj⟩
  · exfalso
    have key : ∀ y : ↥(U.toScheme),
        ideal_sheaf_smooth_resolution.ideal_sheaf_order (Scheme.IdealSheafData.vanishingIdeal T) (U.ι.base y) = ⊤ := by
      intro y
      have h1 : ideal_sheaf_smooth_resolution.ideal_sheaf_data_restrict (Scheme.IdealSheafData.vanishingIdeal T) U
          = c.pullback_ideal (∅ : Finset (Fin m)) := by rw [hD, h_house_bound_11]
      have h2 : (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
          = (⊥ : (ideal_sheaf_smooth_resolution.affine_space_scheme k m).IdealSheafData).comap c.map := by
        rw [← ideal_sheaf_smooth_resolution.ideal_sheaf_data_restrict_eq_comap, h1, ideal_sheaf_smooth_resolution.tale_chart_data.pullback_ideal_eq,
          ideal_sheaf_smooth_resolution.affine_patch_empty_is_bot]
      have h3 : ideal_sheaf_smooth_resolution.stalk_ideal ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y
          = ideal_sheaf_smooth_resolution.stalk_ideal (⊥ : (U.toScheme).IdealSheafData) y := by
        rw [h2, ideal_sheaf_smooth_resolution.ideal_sheaf_comap_stalk_eq, ideal_sheaf_smooth_resolution.ideal_sheaf_bot_stalk, Ideal.map_bot,
          ideal_sheaf_smooth_resolution.ideal_sheaf_bot_stalk]
      have h4 : ideal_sheaf_smooth_resolution.ideal_sheaf_order ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y = ⊤ := by
        rw [ideal_sheaf_smooth_resolution.multiplicity_depends_on_stalk_ideal h3, ideal_sheaf_smooth_resolution.ideal_sheaf_order_bot_top]
      exact (ideal_sheaf_smooth_resolution.ideal_sheaf_comap_open_immersion U.ι
        (Scheme.IdealSheafData.vanishingIdeal T) y).symm.trans h4
    have hUT : (U : Set ↥W) ⊆ (T : Set ↥W) := by
      intro z hz
      have hrange : Set.range U.ι.base = (U : Set ↥W) := by simp
      obtain ⟨y, rfl⟩ : z ∈ Set.range U.ι.base := by rw [hrange]; exact hz
      have reduction_coordinate_height_dichotomy : (1 : ℕ∞) ≤ ideal_sheaf_smooth_resolution.ideal_sheaf_order (Scheme.IdealSheafData.vanishingIdeal T)
          (U.ι.base y) := by
        rw [key y]; exact le_top
      have h7 := (ideal_sheaf_smooth_resolution.multiplicity_pos_iff_support _ _).1 reduction_coordinate_height_dichotomy
      rw [h_coeff_bounded_3] at h7
      exact h7
    obtain ⟨C, hC, hxC⟩ := point_in_irreducible_component (↥W) x
    refine hcomp C hC ?_
    intro z hzC
    by_contra hypothesis_z
    obtain ⟨w, h_cont_diff_12, h_intro_96, h_w_mem_t⟩ := hC.1.2 (U : Set ↥W) ((T : Set ↥W)ᶜ) U.isOpen
      T.2.isOpen_compl ⟨x, hxC, hxU⟩ ⟨z, hzC, hypothesis_z⟩
    exact h_w_mem_t (hUT h_intro_96)
  · exact ideal_sheaf_smooth_resolution.ideal_sheaf_data_order_eq_one_on_support_v2 p hU c S j hj
      (Scheme.IdealSheafData.vanishingIdeal T) hD x hxU h_is_integral_27

end ideal_sheaf_smooth_resolution.open_immersion_smooth_transfer

end
