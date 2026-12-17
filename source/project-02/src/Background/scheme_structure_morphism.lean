import Mathlib
import Background.differential_ideal_closure
import Background.jacobi_radical_localization
import Background.ideal_sheaf_pullback

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

theorem open_subset_preimage_top (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    U ≤ p ⁻¹ᵁ ⊤ := by
  intro _ _
  trivial

noncomputable def structure_morphism_ring_hom (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_subset_preimage_top k p U)).hom

theorem structure_morphism_ring_hom_unfold (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    structure_morphism_ring_hom k p U =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_subset_preimage_top k p U)).hom :=
  rfl

theorem structure_morphism_compat_restriction (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.comp (structure_morphism_ring_hom k p U) =
      structure_morphism_ring_hom k p V := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (open_subset_preimage_top k p U)) ≫
      X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ V (open_subset_preimage_top k p V) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  rw [structure_morphism_ring_hom_unfold k p U, structure_morphism_ring_hom_unfold k p V, ← CommRingCat.hom_comp, key]

theorem structure_morphism_compat_restriction_elem (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) (a : k) :
    (X.presheaf.map (homOfLE h).op).hom (structure_morphism_ring_hom k p U a) =
      structure_morphism_ring_hom k p V a :=
  DFunLike.congr_fun (structure_morphism_compat_restriction k p h) a

@[reducible] noncomputable def structure_morphism_algebra (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  (structure_morphism_ring_hom k p U).toAlgebra

theorem algebra_map_eq_structure_morphism (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    @algebraMap k Γ(X, U) _ _ (structure_morphism_algebra k p U) = structure_morphism_ring_hom k p U :=
  rfl

theorem is_scalar_tower_basic_open (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (f : Γ(X, U))
    [Algebra k Γ(X, U)] [Algebra k Γ(X, X.basicOpen f)]
    [Algebra Γ(X, U) Γ(X, X.basicOpen f)]
    (hU : algebraMap k Γ(X, U) = structure_morphism_ring_hom k p U)
    (hV : algebraMap k Γ(X, X.basicOpen f) = structure_morphism_ring_hom k p (X.basicOpen f))
    (hres : algebraMap Γ(X, U) Γ(X, X.basicOpen f) =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) :
    IsScalarTower k Γ(X, U) Γ(X, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [hV, hres, hU, structure_morphism_compat_restriction_elem]

theorem finite_type_affine_section (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = structure_morphism_ring_hom k p U.1) :
    Algebra.FiniteType k Γ(X, U.1) := by
  have hft : (p.appLE ⊤ U.1 (open_subset_preimage_top k p U.1)).hom.FiniteType := by
    apply Scheme.Hom.finiteType_appLE p (isAffineOpen_top _) U.2
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
  have hsurj : Function.Surjective ⇑(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, DFunLike.congr_fun hcomp y⟩
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hsurj
  have hst : (structure_morphism_ring_hom k p U.1).FiniteType := by
    rw [structure_morphism_ring_hom_unfold, CommRingCat.hom_comp]
    exact hft.comp hiso
  have hinst : ‹Algebra k Γ(X, U.1)› = (structure_morphism_ring_hom k p U.1).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => DFunLike.congr_fun h r
  rw [hinst]
  exact hst

theorem noetherian_affine_section (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = structure_morphism_ring_hom k p U.1) :
    IsNoetherianRing Γ(X, U.1) := by
  have : Algebra.FiniteType k Γ(X, U.1) := finite_type_affine_section k p U h
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)

theorem kaehler_finite_presentation (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (U : X.affineOpens) [Algebra k Γ(X, U.1)]
    (h : algebraMap k Γ(X, U.1) = structure_morphism_ring_hom k p U.1) :
    Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := by
  have : Algebra.FiniteType k Γ(X, U.1) := finite_type_affine_section k p U h
  have : IsNoetherianRing Γ(X, U.1) := noetherian_affine_section k p U h
  have : Module.Finite Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := inferInstance
  exact Module.finitePresentation_of_finite ..

private theorem ideal_sheaf_map_basic_open_compat (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U)) =
        @derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  let algebraicity_via_dual_derivations : Algebra k Γ(X, U.1) := structure_morphism_algebra k p U.1
  let alg_morphism_5 : Algebra k Γ(X, X.basicOpen f) := structure_morphism_algebra k p (X.basicOpen f)
  let inst_algebra : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have h_aux_3 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    is_scalar_tower_basic_open k p U.1 f rfl rfl rfl
  have hloc : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have hfp : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    kaehler_finite_presentation k p U rfl
  have hI : Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have key := jacobi_radical_commutes_with_away_localization (k := k) (S' := Γ(X, X.basicOpen f)) f (I.ideal U)
  exact key.trans (congrArg (@derivation_closure_ideal k _ Γ(X, X.basicOpen f) _ alg_morphism_5) hI)

noncomputable def ideal_sheaf_integral_closure (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := @derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U)
  map_ideal_basicOpen := ideal_sheaf_map_basic_open_compat k p I

@[simp] theorem ideal_sheaf_integral_closure_ideal_apply (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (ideal_sheaf_integral_closure k p I).ideal U = @derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) :=
  rfl

theorem ideal_sheaf_le_integral_closure (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    I ≤ ideal_sheaf_integral_closure k p I := by
  have h : ∀ U : X.affineOpens, I.ideal U ≤ (ideal_sheaf_integral_closure k p I).ideal U := by
    intro U
    exact @differential_ideal_contains_original k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U)
  exact h

theorem integral_closure_monotone_ideal_sheaf_smooth_resolution (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    Monotone (ideal_sheaf_integral_closure k p) := by
  intro I J h
  have key : ∀ U : X.affineOpens,
      (ideal_sheaf_integral_closure k p I).ideal U ≤ (ideal_sheaf_integral_closure k p J).ideal U := by
    intro U
    have hU : I.ideal U ≤ J.ideal U := h U
    rw [ideal_sheaf_integral_closure_ideal_apply, ideal_sheaf_integral_closure_ideal_apply]
    exact @differential_ideal_mono k _ _ _ (structure_morphism_algebra k p U.1) _ _ hU
  exact key

theorem integral_closure_mul_le (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I J : X.IdealSheafData) :
    ideal_sheaf_integral_closure k p (I * J) ≤ I * ideal_sheaf_integral_closure k p J ⊔ J * ideal_sheaf_integral_closure k p I := by
  have h : ∀ U : X.affineOpens,
      (ideal_sheaf_integral_closure k p (I * J)).ideal U ≤
        (I * ideal_sheaf_integral_closure k p J ⊔ J * ideal_sheaf_integral_closure k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have key := @differential_ideal_mul_bound k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1)
      (I.ideal U) (J.ideal U)
    have h1 : (ideal_sheaf_integral_closure k p (I * J)).ideal U =
        @derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U * J.ideal U) := by
      rw [ideal_sheaf_integral_closure_ideal_apply, hmul]
    have h2 : @derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) =
        (ideal_sheaf_integral_closure k p I).ideal U := (ideal_sheaf_integral_closure_ideal_apply k p I U).symm
    have h3 : @derivation_closure_ideal k _ _ _ (structure_morphism_algebra k p U.1) (J.ideal U) =
        (ideal_sheaf_integral_closure k p J).ideal U := (ideal_sheaf_integral_closure_ideal_apply k p J U).symm
    rw [h1]
    refine key.trans (sup_le ?_ ?_)
    · rw [h3, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_left U
    · rw [h2, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_right U
  exact h

theorem integral_closure_pow_succ_le (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) (n : ℕ) :
    ideal_sheaf_integral_closure k p (I ^ (n + 1)) ≤ I ^ n * ideal_sheaf_integral_closure k p I := by
  have key : ∀ U : X.affineOpens,
      (ideal_sheaf_integral_closure k p (I ^ (n + 1))).ideal U ≤ (I ^ n * ideal_sheaf_integral_closure k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have house_pow_le_pow_house : ∀ m : ℕ, (I ^ m).ideal U = I.ideal U ^ m := fun m =>
      congrFun (Scheme.IdealSheafData.ideal_pow I m) U
    rw [hmul, ideal_sheaf_integral_closure_ideal_apply, ideal_sheaf_integral_closure_ideal_apply, house_pow_le_pow_house, house_pow_le_pow_house]
    exact @differential_ideal_power_bound k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) n
  exact key

noncomputable def iterated_integral_closure (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => ideal_sheaf_integral_closure k p (iterated_integral_closure k p r I)

@[simp] theorem iterated_integral_closure_zero (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) : iterated_integral_closure k p 0 I = I :=
  rfl

theorem iterated_integral_closure_succ (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    iterated_integral_closure k p (r + 1) I = ideal_sheaf_integral_closure k p (iterated_integral_closure k p r I) :=
  rfl

theorem iterated_integral_closure_one (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    iterated_integral_closure k p 1 I = ideal_sheaf_integral_closure k p I :=
  rfl

theorem iterated_integral_closure_add (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r s : ℕ) (I : X.IdealSheafData) :
    iterated_integral_closure k p (r + s) I =
      iterated_integral_closure k p r (iterated_integral_closure k p s I) := by
  induction r with
  | zero => rw [Nat.zero_add, iterated_integral_closure_zero]
  | succ n ih =>
      rw [add_right_comm, iterated_integral_closure_succ, iterated_integral_closure_succ, ih]

@[simp] theorem iterated_integral_closure_ideal_apply (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (iterated_integral_closure k p r I).ideal U =
      @jacobic_iterate k _ _ _ (structure_morphism_algebra k p U.1) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [iterated_integral_closure_zero,
        @jacobic_iterate_zero k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U)]
  | succ n ih =>
      rw [iterated_integral_closure_succ, ideal_sheaf_integral_closure_ideal_apply, ih,
        @jacobic_iterate_succ k _ _ _ (structure_morphism_algebra k p U.1) n (I.ideal U)]

theorem le_iterated_integral_closure (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    I ≤ iterated_integral_closure k p r I := by
  induction r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterated_integral_closure_succ]
    exact le_trans ih (ideal_sheaf_le_integral_closure k p (iterated_integral_closure k p n I))

theorem iterated_integral_closure_monotone (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) :
    Monotone (iterated_integral_closure k p r) := by
  induction r with
  | zero =>
    intro I J h
    exact h
  | succ n ih =>
    intro I J h
    rw [iterated_integral_closure_succ, iterated_integral_closure_succ]
    exact integral_closure_monotone_ideal_sheaf_smooth_resolution k p (ih h)

end ideal_sheaf_smooth_resolution
