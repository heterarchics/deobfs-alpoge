import Mathlib
import Background.scheme_structure_morphism
import Background.derivation_ideal_closure
import Background.derivation_localization_ideal

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_data_localization_compatibility (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@deriv_closure_of_ideal k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) (I.ideal U)) =
        @deriv_closure_of_ideal k _ _ _ (structure_morphism_algebra k p (X.affineBasicOpen f).1)
          (P.ideal (X.affineBasicOpen f)) (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  have h_affine_open_5 : IsAffineOpen U.1 := U.2
  let algebraicity_via_dual_derivations : Algebra k Γ(X, U.1) := structure_morphism_algebra k p U.1
  let alg_morphism_5 : Algebra k Γ(X, X.basicOpen f) := structure_morphism_algebra k p (X.basicOpen f)
  let inst_algebra : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have is_scalar_tower_map : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    is_scalar_tower_basic_open k p U.1 f rfl rfl rfl
  have loc : IsLocalization.Away f Γ(X, X.basicOpen f) := h_affine_open_5.isLocalization_basicOpen f
  have partial_sum_mul_element : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    kaehler_finite_presentation k p U rfl
  have discrete_valuation_ring_noetherian : IsNoetherianRing Γ(X, U.1) := noetherian_affine_section k p U rfl
  have hP : (P.ideal U).FG := IsNoetherian.noetherian _
  have key := jacobic_product_commutes_away_localization (S' := Γ(X, X.basicOpen f)) k f hP (I.ideal U)
  rw [← P.map_ideal_basicOpen U f, ← I.map_ideal_basicOpen U f]
  exact key

noncomputable def colon_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := @deriv_closure_of_ideal k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) (I.ideal U)
  map_ideal_basicOpen := ideal_sheaf_data_localization_compatibility k p P I

@[simp] theorem colon_ideal_sheaf_ideal_apply (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) (U : X.affineOpens) :
    (colon_ideal_sheaf k p P I).ideal U =
      @deriv_closure_of_ideal k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) (I.ideal U) :=
  rfl

theorem le_colon_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P I : X.IdealSheafData) :
    I ≤ colon_ideal_sheaf k p P I := by
  intro U
  exact @deriv_closure_contains_J k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) (I.ideal U)

theorem monotone_colon_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P : X.IdealSheafData) :
    Monotone (colon_ideal_sheaf k p P) := by
  intro I J h U
  exact @colon_mono_ideal_sheaf_smooth_resolution k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U)
    (I.ideal U) (J.ideal U) (h U)

theorem colon_le_saturation (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    colon_ideal_sheaf k p P I ≤ ideal_sheaf_integral_closure k p I := by
  intro U
  exact @colon_le_sat k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) (I.ideal U)

noncomputable def iterate_colon_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) : ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => colon_ideal_sheaf k p P (iterate_colon_ideal_sheaf k p P r I)

@[simp] theorem iterate_colon_zero (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : iterate_colon_ideal_sheaf k p P 0 I = I :=
  rfl

theorem iterate_colon_succ (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P (r + 1) I =
      colon_ideal_sheaf k p P (iterate_colon_ideal_sheaf k p P r I) :=
  rfl

theorem iterate_colon_one (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P 1 I = colon_ideal_sheaf k p P I :=
  rfl

theorem iterate_colon_add (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r s : ℕ) (I : X.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P (r + s) I =
      iterate_colon_ideal_sheaf k p P r (iterate_colon_ideal_sheaf k p P s I) := by
  induction r with
  | zero =>
      rw [Nat.zero_add, iterate_colon_zero]
  | succ r ih =>
      have hrs : r + 1 + s = (r + s) + 1 := by omega
      rw [hrs, iterate_colon_succ, iterate_colon_succ, ih]

@[simp] theorem iterate_colon_ideal_apply (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) (U : X.affineOpens) :
    (iterate_colon_ideal_sheaf k p P r I).ideal U =
      @colon_iterate k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [iterate_colon_zero,
        @colon_iterate_zero k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) (I.ideal U)]
  | succ r ih =>
      rw [iterate_colon_succ, colon_ideal_sheaf_ideal_apply, ih,
        @colon_iterate_succ k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) r (I.ideal U)]

theorem le_iterate_colon (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    I ≤ iterate_colon_ideal_sheaf k p P r I := by
  induction r with
  | zero => exact le_of_eq (iterate_colon_zero k p P I).symm
  | succ r ih =>
      rw [iterate_colon_succ]
      exact le_trans ih (le_colon_ideal_sheaf k p P (iterate_colon_ideal_sheaf k p P r I))

theorem monotone_iterate_colon (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) :
    Monotone (iterate_colon_ideal_sheaf k p P r) := by
  induction r with
  | zero =>
      intro I J h
      rw [iterate_colon_zero, iterate_colon_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [iterate_colon_succ, iterate_colon_succ]
      exact monotone_colon_ideal_sheaf k p P (ih h)

theorem iterate_colon_monotone_in_r (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) {r r' : ℕ} (h : r ≤ r') (I : X.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P r I ≤ iterate_colon_ideal_sheaf k p P r' I := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iterate_colon_add k p P r s I]
  exact monotone_iterate_colon k p P r (le_iterate_colon k p P s I)

theorem iterated_colon_bounded_by_integral_closure (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P r I ≤ iterated_integral_closure k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((iterate_colon_zero k p P I).trans (iterated_integral_closure_zero k p I).symm)
  | succ r ih =>
      rw [iterate_colon_succ, iterated_integral_closure_succ]
      exact le_trans
        (colon_le_saturation k p P (iterate_colon_ideal_sheaf k p P r I))
        (integral_closure_monotone_ideal_sheaf_smooth_resolution k p ih)

end ideal_sheaf_smooth_resolution
