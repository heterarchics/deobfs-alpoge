import Mathlib
import Background.kaehler_differential_tensor
import Background.differential_ideal_closure
import Background.jacobi_radical_localization
import Background.scheme_structure_morphism
import Background.ideal_order_maximal_power
import Background.stalk_ideal_germ
import Background.weighted_derivation_congruence

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

noncomputable def stalk_ring_hom_from_spec (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (structure_morphism_ring_hom k p ⊤)

@[reducible] noncomputable def stalk_algebra_from_spec (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (stalk_ring_hom_from_spec k p x).toAlgebra

theorem stalk_algebra_map_eq_ring_hom (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    @algebraMap k (X.presheaf.stalk x) _ _ (stalk_algebra_from_spec k p x) = stalk_ring_hom_from_spec k p x :=
  rfl

theorem germ_comp_spec_map_eq_stalk_hom (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (structure_morphism_ring_hom k p U) = stalk_ring_hom_from_spec k p x := by
  have hle : U ≤ (⊤ : X.Opens) := le_top
  have key : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ U x hx
      = X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x) := by
    simp
  have F_a_relation : (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE hle).op).hom
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom := by
    rw [← CommRingCat.hom_comp, key]
  show (X.presheaf.germ U x hx).hom.comp (structure_morphism_ring_hom k p U)
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom.comp (structure_morphism_ring_hom k p ⊤)
  rw [← F_a_relation, RingHom.comp_assoc, structure_morphism_compat_restriction k p hle]

theorem germ_comp_spec_map_apply (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) (a : k) :
    (X.presheaf.germ U x hx).hom (structure_morphism_ring_hom k p U a) = stalk_ring_hom_from_spec k p x a :=
  DFunLike.congr_fun (germ_comp_spec_map_eq_stalk_hom k p U x hx) a

theorem stalk_is_scalar_tower (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hU : algebraMap k Γ(X, U) = structure_morphism_ring_hom k p U)
    (h_stalk_ideal_eq : algebraMap k (X.presheaf.stalk x) = stalk_ring_hom_from_spec k p x)
    (germ_eq_f : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [h_stalk_ideal_eq, germ_eq_f, hU, germ_comp_spec_map_eq_stalk_hom]

theorem ideal_transform_commutes_with_stalk_map (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) :
    stalk_ideal (ideal_sheaf_integral_closure k p I) x =
      @derivation_closure_ideal k _ _ _ (stalk_algebra_from_spec k p x) (stalk_ideal I x) := by
  rcases isEmpty_or_nonempty {U : X.affineOpens // x ∈ U.1.1} with hE | ⟨⟨U, hx⟩⟩
  · have h1 : ∀ J : X.IdealSheafData, stalk_ideal J x = ⊥ := fun J =>
      iSup_of_empty (fun U : {U : X.affineOpens // x ∈ U.1.1} =>
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1))
    rw [h1 (ideal_sheaf_integral_closure k p I), h1 I]
    exact (@differential_ideal_bot k _ _ _ (stalk_algebra_from_spec k p x)).symm
  · have hU : IsAffineOpen U.1 := U.2
    let eval_transfer_via_ring_homomorphism : Algebra k Γ(X, U.1) := structure_morphism_algebra k p U.1
    let stalk_alg : Algebra k (X.presheaf.stalk x) := stalk_algebra_from_spec k p x
    let germ_algebra_roth_type_height_bounds : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
      (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk x) :=
      stalk_is_scalar_tower k p U.1 x hx rfl rfl rfl
    have : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
      kaehler_finite_presentation k p U rfl
    have h_is_localization : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    rw [stalk_ideal_eq_germ_image (ideal_sheaf_integral_closure k p I) x U hx,
      stalk_ideal_eq_germ_image I x U hx, ideal_sheaf_integral_closure_ideal_apply]
    exact jacobian_ideal_map_equality (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (I.ideal U)

theorem iterated_ideal_transform_commutes_with_stalk_map (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (x : X) :
    stalk_ideal (iterated_integral_closure k p r I) x =
      @jacobic_iterate k _ _ _ (stalk_algebra_from_spec k p x) r (stalk_ideal I x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h := ideal_transform_commutes_with_stalk_map k p (iterated_integral_closure k p r I) x
      rw [iterated_integral_closure_succ, h, ih, jacobic_iterate_succ]

theorem order_bound_under_ideal_transform (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n : ℕ) (h : ((n + 1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order I x) :
    (n : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_integral_closure k p I) x := by
  rw [le_ideal_sheaf_order_iff_pow_le_stalk] at h ⊢
  rw [ideal_transform_commutes_with_stalk_map k p I x]
  have key := @jacobic_submodule_of_le_power k _ _ _ (stalk_algebra_from_spec k p x)
    (stalk_ideal I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + 1) h
  rwa [Nat.add_sub_cancel] at key

theorem order_bound_under_iterated_ideal_transform (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n r : ℕ) (h : ((n + r : ℕ) : ℕ∞) ≤ ideal_sheaf_order I x) :
    (n : ℕ∞) ≤ ideal_sheaf_order (iterated_integral_closure k p r I) x := by
  rw [le_ideal_sheaf_order_iff_pow_le_stalk] at h ⊢
  rw [iterated_ideal_transform_commutes_with_stalk_map k p r I x]
  have key := @symbolic_power_ideal_containment k _ _ _ (stalk_algebra_from_spec k p x)
    (stalk_ideal I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + r) r h
  rwa [Nat.add_sub_cancel] at key

theorem vanishing_subscheme_inclusion_under_transform (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (r m : ℕ) :
    ideal_sheaf_vanishing_set I m ⊆ ideal_sheaf_vanishing_set (iterated_integral_closure k p r I) (m - r) := by
  rcases Nat.lt_or_ge m r with h | h
  · rw [show m - r = 0 from Nat.sub_eq_zero_of_le (le_of_lt h), ideal_sheaf_vanishing_zero]
    exact Set.subset_univ _
  · intro x hx
    rw [ideal_sheaf_vanishing_set_mem] at hx ⊢
    refine order_bound_under_iterated_ideal_transform k p I x (m - r) r ?_
    rw [Nat.sub_add_cancel h]
    exact hx

private theorem formally_smooth_of_iso_to_algebra_map (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra k R] (e : k ≃+* R) (he : ∀ x : k, e x = algebraMap k R x) :
    Algebra.FormallySmooth k R := by
  have : Algebra.FormallySmooth k k := inferInstance
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => he x))

theorem smooth_affine_open_formally_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (h : algebraMap k Γ(X, U) = structure_morphism_ring_hom k p U) :
    Algebra.FormallySmooth k Γ(X, U) := by
  have hQ : RingHom.Smooth (p.appLE ⊤ U (open_subset_preimage_top k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (open_subset_preimage_top k p U)
  let algebra_inst_2 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (open_subset_preimage_top k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have : Algebra.FormallySmooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hS.formallySmooth
  let algebra_instance : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(Spec (CommRingCat.of k), ⊤) :=
    formally_smooth_of_iso_to_algebra_map k Γ(Spec (CommRingCat.of k), ⊤)
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv (fun _ => rfl)
  have : IsScalarTower k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' (h.trans rfl)
  exact Algebra.FormallySmooth.comp k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U)

private theorem smooth_affine_open_noetherian (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have : IsNoetherianRing k := inferInstance
  have hQ : RingHom.Smooth (p.appLE ⊤ U (open_subset_preimage_top k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (open_subset_preimage_top k p U)
  let algebra_inst_2 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (open_subset_preimage_top k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_surjective k (↥Γ(Spec (CommRingCat.of k), ⊤)) e.toRingHom e.surjective
  obtain ⟨n, f, hf, -⟩ := hS.finitePresentation
  exact isNoetherianRing_of_surjective
    (MvPolynomial (Fin n) (↥Γ(Spec (CommRingCat.of k), ⊤))) (↥Γ(X, U)) f.toRingHom hf

theorem smooth_stalk_noetherian (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := ⟨fun U => smooth_affine_open_noetherian k p U.1 U.2⟩
  infer_instance

private theorem exists_affine_open_containing_point_basic (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, X.affineCover.covers x,
    isAffineOpen_opensRange _⟩

theorem smooth_stalk_formally_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    @Algebra.FormallySmooth k _ _ _ (stalk_algebra_from_spec k p x) := by
  obtain ⟨U, hxU, hU⟩ := exists_affine_open_containing_point_basic X x
  let algebraicity_via_dual_derivations : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let alg_map : Algebra k (X.presheaf.stalk x) := stalk_algebra_from_spec k p x
  let germ_algebra : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have scalar_tower_stalk : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    stalk_is_scalar_tower k p U x hxU rfl rfl rfl
  have h_formally_smooth_2 : Algebra.FormallySmooth k Γ(X, U) := smooth_affine_open_formally_smooth k p U hU rfl
  have h_is_localization_5 : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have h_formally_smooth_5 : Algebra.FormallySmooth Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(X, U) (X.presheaf.stalk x)

private theorem kaehler_differential_finite_localization (k A B : Type u) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    (hfin : Module.Finite A (KaehlerDifferential k A)) :
    Module.Finite B (KaehlerDifferential k B) := by
  have := hfin
  have : IsLocalizedModule M (KaehlerDifferential.map k k A B) := inferInstance
  have hbc : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map k k A B)
  have : Module.Finite B (TensorProduct A B (KaehlerDifferential k A)) := inferInstance
  exact Module.Finite.equiv hbc.equiv

theorem smooth_stalk_finite_kahler (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalk_algebra_from_spec k p x
    Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let alg_map : Algebra k (X.presheaf.stalk x) := stalk_algebra_from_spec k p x
  show Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x))
  obtain ⟨U, hxU, h_affine_open_5⟩ := exists_affine_open_containing_point_basic X x
  let algebra_inst_2 : Algebra k Γ(X, U) := structure_morphism_algebra k p U
  let germ_algebra : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    stalk_is_scalar_tower k p U x hxU rfl rfl rfl
  have : IsLocalization (h_affine_open_5.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := h_affine_open_5.isLocalization_stalk ⟨x, hxU⟩
  have : Module.FinitePresentation Γ(X, U) (KaehlerDifferential k Γ(X, U)) :=
    kaehler_finite_presentation k p ⟨U, h_affine_open_5⟩ rfl
  exact kaehler_differential_finite_localization k Γ(X, U) (X.presheaf.stalk x)
    (h_affine_open_5.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl inferInstance

private theorem kahler_differential_free_local_noetherian (k : Type u) [Field k] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Module.Finite A (KaehlerDifferential k A)] :
    Module.Free A (KaehlerDifferential k A) := by
  have _h1 : Module.FinitePresentation A (KaehlerDifferential k A) :=
    Module.finitePresentation_of_finite ..
  have _h2 : Module.Projective A (KaehlerDifferential k A) := inferInstance
  have pade_approximation_hyp : Module.Flat A (KaehlerDifferential k A) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

theorem smooth_stalk_kahler_free (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalk_algebra_from_spec k p x
    Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let stalk_alg : Algebra k (X.presheaf.stalk x) := stalk_algebra_from_spec k p x
  have noetherian_threshold_3 : IsNoetherianRing (X.presheaf.stalk x) := smooth_stalk_noetherian k p x
  have stalk_smooth : Algebra.FormallySmooth k (X.presheaf.stalk x) := smooth_stalk_formally_smooth k p x
  have h_last_hypothesis_2 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    smooth_stalk_finite_kahler k p x
  exact kahler_differential_free_local_noetherian k (X.presheaf.stalk x)

theorem natural_number_is_unit_in_char_zero_stalk (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  have kernel_nonzero : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : IsUnit ((n : ℕ) : k) := IsUnit.mk0 _ kernel_nonzero
  have h := hk.map (stalk_ring_hom_from_spec k p x)
  rwa [map_natCast] at h

private theorem formally_smooth_of_algebraic_extension (k : Type u) [Field k] [CharZero k] (L : Type u)
    [Field L] [Algebra k L] (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [Algebra A₀ L]
    [IsScalarTower k A₀ L] [Algebra.FormallySmooth k A₀] [Algebra.IsAlgebraic A₀ L]
    (hinj : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth k L := by
  have hunit : ∀ y : nonZeroDivisors A₀, IsUnit (algebraMap A₀ L y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr (fun hy => ?_)
    have h0 : (y : A₀) = 0 := hinj (by rw [hy, map_zero])
    exact nonZeroDivisors.coe_ne_zero y h0
  let alg_lift_2 : Algebra (FractionRing A₀) L := (IsLocalization.lift hunit).toAlgebra
  have h_tower_3 : IsScalarTower k A₀ (FractionRing A₀) := inferInstance
  have h_scalar_tower_18 : IsScalarTower A₀ (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have h_scalar_tower_6 : IsScalarTower k (FractionRing A₀) L := by
    refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
    rw [IsScalarTower.algebraMap_apply k A₀ (FractionRing A₀) c,
      ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) L,
      ← IsScalarTower.algebraMap_apply k A₀ L]
  have h_formally_smooth : Algebra.FormallySmooth A₀ (FractionRing A₀) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A₀)
  have h_formally_smooth_7 : Algebra.FormallySmooth k (FractionRing A₀) :=
    Algebra.FormallySmooth.comp k A₀ (FractionRing A₀)
  have h_char_zero : CharZero (FractionRing A₀) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap k (FractionRing A₀)))
  have fraction_ring_is_algebraic : Algebra.IsAlgebraic (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    obtain ⟨q, zero_character_bounded_denominator, hqa⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic A₀ a)
    refine ⟨q.map (algebraMap A₀ (FractionRing A₀)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective A₀ (FractionRing A₀))).mpr zero_character_bounded_denominator
    · rw [Polynomial.aeval_map_algebraMap]
      exact hqa
  have h_is_separable_3 : Algebra.IsSeparable (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    exact (minpoly.irreducible
      ((Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic (FractionRing A₀) a).isIntegral)).separable
  have formally_etale_3 : Algebra.FormallyEtale (FractionRing A₀) L :=
    Algebra.FormallyEtale.of_isSeparable ..
  have h_formally_smooth_3 : Algebra.FormallySmooth (FractionRing A₀) L := inferInstance
  exact Algebra.FormallySmooth.comp k (FractionRing A₀) L

private theorem formally_smooth_of_transcendence_basis (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra k L] {ι : Type u} {x : ι → L}
    (hx : IsTranscendenceBasis k x) : Algebra.FormallySmooth k L := by
  have hai : AlgebraicIndependent k x := hx.1
  have h_formally_smooth_6 : Algebra.FormallySmooth k ↥(Algebra.adjoin k (Set.range x)) :=
    Algebra.FormallySmooth.of_equiv hai.aevalEquiv
  have h_is_algebraic_6 : Algebra.IsAlgebraic ↥(Algebra.adjoin k (Set.range x)) L := hx.isAlgebraic
  have h_adjoin_is_domain : IsDomain ↥(Algebra.adjoin k (Set.range x)) := inferInstance
  exact formally_smooth_of_algebraic_extension k L ↥(Algebra.adjoin k (Set.range x))
    (fun a b h => Subtype.ext h)

private theorem formally_smooth_char_zero_field (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  exact formally_smooth_of_transcendence_basis k L hB

theorem residue_field_formally_smooth_smooth_morphism (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    [Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
    (_h : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (IsLocalRing.residue (X.presheaf.stalk x)).comp (stalk_ring_hom_from_spec k p x)) :
    Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  formally_smooth_char_zero_field k (IsLocalRing.ResidueField (X.presheaf.stalk x))

theorem jet_order_decreases_under_truncation (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (x : X) {r : ℕ} (hr : ideal_sheaf_order I x = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    ideal_sheaf_order (iterated_integral_closure k p j I) x = ((r - j : ℕ) : ℕ∞) := by
  let stalk_alg : Algebra k (X.presheaf.stalk x) := stalk_algebra_from_spec k p x
  have noetherian_threshold_3 : IsNoetherianRing (X.presheaf.stalk x) := smooth_stalk_noetherian k p x
  have stalk_smooth : Algebra.FormallySmooth k (X.presheaf.stalk x) := smooth_stalk_formally_smooth k p x
  have h_last_hypothesis_2 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    smooth_stalk_finite_kahler k p x
  have kaehler_free : Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    smooth_stalk_kahler_free k p x
  let residue_field_alg : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (stalk_ring_hom_from_spec k p x)).toAlgebra
  have scalar_tower_stalk : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have formally_smooth_3 : Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    residue_field_formally_smooth_smooth_morphism k p x rfl
  obtain ⟨h, y, δ, h_deformation, hδ⟩ := dual_derivations_for_maximal_ideal_generators k (X.presheaf.stalk x)
  have hI' : ideal_order (stalk_ideal I x) = (r : ℕ∞) := by
    rw [← ideal_sheaf_order_def]; exact hr
  rw [ideal_sheaf_order_def, iterated_ideal_transform_commutes_with_stalk_map k p j I x]
  exact iterated_jacobian_ideal_order k y δ hδ h_deformation
    (fun n hn => natural_number_is_unit_in_char_zero_stalk k p x hn) hI' hj

private theorem enat_eq_top_or_nat (a : ℕ∞) : a = ⊤ ∨ ∃ n : ℕ, a = (n : ℕ∞) := by
  rcases eq_or_ne a ⊤ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a.toNat, (ENat.natCast_toNat h).symm⟩

theorem support_truncation_shift (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    {r m : ℕ} (h : r < m) :
    ideal_sheaf_vanishing_set (iterated_integral_closure k p r I) (m - r) = ideal_sheaf_vanishing_set I m := by
  refine Set.Subset.antisymm ?_ (vanishing_subscheme_inclusion_under_transform k p I r m)
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem] at hx ⊢
  rcases enat_eq_top_or_nat (ideal_sheaf_order I x) with htop | ⟨n, hn⟩
  · rw [htop]
    exact le_top
  · rcases Nat.lt_or_ge n r with hnr | hrn
    · exfalso
      have house_zero_eq_zero_house_function_and_theta_polynomials : ideal_sheaf_order (iterated_integral_closure k p n I) x = ((n - n : ℕ) : ℕ∞) :=
        jet_order_decreases_under_truncation k p I x hn le_rfl
      simp only [Nat.sub_self, Nat.cast_zero] at house_zero_eq_zero_house_function_and_theta_polynomials
      have hsplit : r - n + n = r := by omega
      have bound_add_diophantine_approximation_bounds_7 : iterated_integral_closure k p (r - n + n) I =
          iterated_integral_closure k p (r - n) (iterated_integral_closure k p n I) :=
        iterated_integral_closure_add k p (r - n) n I
      rw [hsplit] at bound_add_diophantine_approximation_bounds_7
      have hle : iterated_integral_closure k p n I ≤ iterated_integral_closure k p r I := by
        rw [bound_add_diophantine_approximation_bounds_7]
        exact le_iterated_integral_closure k p (r - n) (iterated_integral_closure k p n I)
      have h1 : ideal_sheaf_order (iterated_integral_closure k p r I) x ≤ 0 := by
        have h2 := ideal_sheaf_order_antitone hle x
        rwa [house_zero_eq_zero_house_function_and_theta_polynomials] at h2
      have h3 : ((m - r : ℕ) : ℕ∞) ≤ 0 := le_trans hx h1
      have h4 : m - r ≤ 0 := by exact_mod_cast h3
      omega
    · have key : ideal_sheaf_order (iterated_integral_closure k p r I) x = ((n - r : ℕ) : ℕ∞) :=
        jet_order_decreases_under_truncation k p I x hn hrn
      rw [key] at hx
      have hmn : m - r ≤ n - r := by exact_mod_cast hx
      have hmn' : m ≤ n := by omega
      rw [hn]
      exact_mod_cast hmn'

theorem support_truncation_equals_order_locus (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) :
    ((iterated_integral_closure k p (m - 1) I).support : Set X) = ideal_sheaf_vanishing_set I m := by
  have h1 : m - 1 < m := by omega
  have h2 : m - (m - 1) = 1 := by omega
  have h3 := support_truncation_shift k p I (r := m - 1) (m := m) h1
  rw [h2] at h3
  rw [← h3]
  ext x
  exact (ideal_sheaf_vanishing_one_iff_support (iterated_integral_closure k p (m - 1) I) x).symm

theorem order_locus_is_closed (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) : IsClosed (ideal_sheaf_vanishing_set I m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [ideal_sheaf_vanishing_zero]
    exact isClosed_univ
  · have hm1 : 1 ≤ m := by omega
    rw [← support_truncation_equals_order_locus           k p I hm1]
    exact (iterated_integral_closure          k p (m - 1) I).support.2

private theorem empty_support_implies_top_ideal {X : Scheme.{u}} (J : X.IdealSheafData)
    (left_kernel_of_one_minus_eps : (J.support : Set X) = (∅ : Set X)) (U : X.affineOpens) :
    J.ideal U = ⊤ := by
  have hcover : (⨆ f : (J.ideal U : Set Γ(X, U.1)), X.basicOpen (f : Γ(X, U.1))) = U.1 := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, U.1))) ?_
    rw [SetLike.le_def]
    intro x hxU
    have hxs : x ∉ J.support := by
      intro hc
      have hmem : x ∈ (J.support : Set X) := hc
      rw [left_kernel_of_one_minus_eps] at hmem
      simp at hmem
    have hnle : ¬ stalk_ideal J x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun hc =>
      hxs ((mem_support_iff_stalk_le_maximal_ideal J x).mpr hc)
    rw [stalk_ideal_eq_germ_image J x U hxU, Ideal.map_le_iff_le_comap,
      SetLike.not_le_iff_exists] at hnle
    obtain ⟨a, ha, main_implication_one_holds_number_theoretic_transfer⟩ := hnle
    have hbo : x ∈ X.basicOpen a := by
      refine (X.mem_basicOpen a x hxU).mpr ?_
      by_contra hc
      exact main_implication_one_holds_number_theoretic_transfer (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr hc)))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hbo⟩
  have h_deformation := (IsAffineOpen.iSup_basicOpen_eq_self_iff U.2).mp hcover
  rwa [Ideal.span_eq] at h_deformation

theorem empty_order_locus_implies_trivial_truncation (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) (h : ideal_sheaf_vanishing_set I (m + 1) = (∅ : Set X)) :
    iterated_integral_closure k p m I = ⊤ := by
  have hsupp : ((iterated_integral_closure k p m I).support : Set X) = (∅ : Set X) := by
    have h2 := support_truncation_equals_order_locus k p I (m := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.trans h
  refine le_antisymm le_top ?_
  intro U
  rw [empty_support_implies_top_ideal (iterated_integral_closure k p m I) hsupp U]
  exact le_top

end ideal_sheaf_smooth_resolution
