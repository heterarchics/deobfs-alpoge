import Mathlib
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.affine_open_neighborhoods
import Background.prime_ideal_intersection
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open AlgebraicGeometry CategoryTheory

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}}

def ideal_sheaf_bounded_by (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, ideal_sheaf_order I x ≤ (m : ℕ∞)

theorem ideal_sheaf_bounded_by_iff (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_bounded_by I m ↔ ∀ x : X, ideal_sheaf_order I x ≤ (m : ℕ∞) := Iff.rfl

structure ideal_sheaf_bounded_and_nonvanishing (I : X.IdealSheafData) (m : ℕ) : Prop where
  invariant_preservation_second : ideal_sheaf_bounded_by I m
  vanishing_set_nonempty : (ideal_sheaf_vanishing_set I m).Nonempty

def lcm_of_range (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem lcm_of_range_unfold (m : ℕ) : lcm_of_range m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem lcm_of_range_one_eq_one : lcm_of_range 1 = 1 := rfl

def factorial_times_lcm (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * lcm_of_range m

theorem factorial_times_lcm_small {m : ℕ} (h : m ≤ 1) : factorial_times_lcm m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * lcm_of_range m) = 1
  exact if_pos h

theorem factorial_times_lcm_large {m : ℕ} (h : 2 ≤ m) : factorial_times_lcm m = (m - 1) * lcm_of_range m := by
  show (if m ≤ 1 then 1 else (m - 1) * lcm_of_range m) = (m - 1) * lcm_of_range m
  exact if_neg (by omega)

theorem factorial_times_lcm_one_eq_one : factorial_times_lcm 1 = 1 := factorial_times_lcm_small le_rfl

noncomputable def ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod

theorem mul_ideal_eq_sup_prod (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod := rfl

noncomputable def optimal_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (factorial_times_lcm m)

theorem optimal_ideal_sheaf_unfold (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : optimal_ideal_sheaf k p I m = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (factorial_times_lcm m) := rfl

def monotone_decreasing_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s : ℕ, ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1) ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s

def supermultiplicative_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s t : ℕ, ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s * ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m t ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + t)

def adjunction_identity_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s : ℕ, ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1)) = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s

def boundary_ideal_identity_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s : ℕ, 1 ≤ s →
      iterated_integral_closure k p (s - 1) (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) =
        iterated_integral_closure k p (m - 1) I

def product_bound_property_ideal_sheaf_smooth_resolution : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s : ℕ, 1 ≤ s →
      iterated_integral_closure k p (s - 1) (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) *
          ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s

def additive_split_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ r t : ℕ, (m - 1) * lcm_of_range m ≤ t →
      ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (r * lcm_of_range m) * ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m t =
        ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (r * lcm_of_range m + t)

def power_identity_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (r * lcm_of_range m) ^ j = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (j * (r * lcm_of_range m))

def exponent_inequality_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * lcm_of_range m →
      iterated_integral_closure k p i (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (r * lcm_of_range m)) ^ (r * lcm_of_range m) ≤
        ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (r * lcm_of_range m) ^ (r * lcm_of_range m - i)

def invariant_preservation_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s : ℕ, 1 ≤ s →
      ideal_sheaf_vanishing_set (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) s = ideal_sheaf_vanishing_set I m ∧ ideal_sheaf_bounded_by (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) s

theorem invariant_preservation_property.apply (h : invariant_preservation_property.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : ideal_sheaf_bounded_and_nonvanishing I m) (s : ℕ) (hs : 1 ≤ s) :
    ideal_sheaf_vanishing_set (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) s = ideal_sheaf_vanishing_set I m ∧ ideal_sheaf_bounded_by (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) s :=
  h k X p I m hm hmax s hs

theorem invariant_preservation_property.invariant_preservation_first (h : invariant_preservation_property.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : ideal_sheaf_bounded_and_nonvanishing I m) (s : ℕ) (hs : 1 ≤ s) :
    ideal_sheaf_vanishing_set (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) s = ideal_sheaf_vanishing_set I m :=
  (h k X p I m hm hmax s hs).1

theorem invariant_preservation_property.invariant_preservation_second (h : invariant_preservation_property.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : ideal_sheaf_bounded_and_nonvanishing I m) (s : ℕ) (hs : 1 ≤ s) :
    ideal_sheaf_bounded_by (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : scheme_tower X),
        (d.tower_conditions p I m E ↔ d.tower_conditions p J (m * s) E) ∧
        (d.tower_conditions p I m E → ∀ i : ℕ, i ≤ d.length →
          ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J (m * s) i) (m * s) = ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m)

def smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → ideal_sheaf_bounded_and_nonvanishing I m →
    ∀ (E : List X.IdealSheafData) (d : scheme_tower X),
      (d.tower_conditions p I m E ↔ d.tower_conditions p (optimal_ideal_sheaf k p I m) (factorial_times_lcm m) E) ∧
      (d.tower_conditions p I m E → ∀ i : ℕ, i ≤ d.length →
        ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution (optimal_ideal_sheaf k p I m) (factorial_times_lcm m) i) (factorial_times_lcm m) =
          ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i) m) ∧
      (iterated_integral_closure k p (factorial_times_lcm m - 1) (optimal_ideal_sheaf k p I m) *
          ideal_sheaf_integral_closure k p (optimal_ideal_sheaf k p I m) ≤ optimal_ideal_sheaf k p I m) ∧
      (∀ i : ℕ, i < factorial_times_lcm m →
        iterated_integral_closure k p i (optimal_ideal_sheaf k p I m) ^ factorial_times_lcm m ≤
          optimal_ideal_sheaf k p I m ^ (factorial_times_lcm m - i))

structure all_hypotheses_bundle_ideal_sheaf_smooth_resolution : Prop where
  smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3 : smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_2.{u}
  ideal_sheaf_data_instance : monotone_decreasing_property.{u}
  ideal_sheaf_data_instance2 : supermultiplicative_property.{u}
  main_theorem_44 : adjunction_identity_property.{u}
  boundary_ideal_identity_main_result : boundary_ideal_identity_property.{u}
  product_bound_property_holds : product_bound_property_ideal_sheaf_smooth_resolution.{u}
  additive_split_property_proof : additive_split_property.{u}
  power_identity_property_proof : power_identity_property.{u}
  exponent_inequality_property_proof : exponent_inequality_property.{u}
  invariant_preservation_property_proof : invariant_preservation_property.{u}
  ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_3 : ideal_sheaf_comparison_property_ideal_sheaf_smooth_resolution_2.{u}

end ideal_sheaf_smooth_resolution
