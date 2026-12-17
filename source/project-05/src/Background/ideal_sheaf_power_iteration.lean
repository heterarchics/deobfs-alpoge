import Mathlib
import Background.differential_ideal_closure
import Background.scheme_structure_morphism

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def ideal_sheaf_power_condition (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, iterated_integral_closure k p i I ^ m ≤ I ^ (m - i)

theorem ideal_sheaf_power_condition_iff (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_power_condition k p I m ↔ ∀ i < m, iterated_integral_closure k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem ideal_sheaf_power_condition.two_pow_q_le_C {I : X.IdealSheafData} {m : ℕ} (h : ideal_sheaf_power_condition k p I m)
    {i : ℕ} (hi : i < m) : iterated_integral_closure k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem ideal_sheaf_power_condition_intro {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, iterated_integral_closure k p i I ^ m ≤ I ^ (m - i)) : ideal_sheaf_power_condition k p I m :=
  h

theorem ideal_sheaf_power_condition_base (I : X.IdealSheafData) : ideal_sheaf_power_condition k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : iterated_integral_closure k p 0 I = I := iterated_integral_closure_zero k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem base_case_zero_step (I : X.IdealSheafData) : ideal_sheaf_power_condition k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def iterate_ideal_sheaf_op (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  iterated_integral_closure k p (m - 1) I

@[simp] theorem iterate_ideal_sheaf_op_unfold (I : X.IdealSheafData) (m : ℕ) :
    iterate_ideal_sheaf_op k p I m = iterated_integral_closure k p (m - 1) I :=
  rfl

theorem iterate_ideal_sheaf_op_one (I : X.IdealSheafData) : iterate_ideal_sheaf_op k p I 1 = I :=
  rfl

theorem iterate_ideal_sheaf_op_on_affine_open (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (iterate_ideal_sheaf_op k p I m).ideal U =
      @jacobic_iterate k _ _ _ (structure_morphism_algebra k p U.1) (m - 1) (I.ideal U) :=
  iterated_integral_closure_ideal_apply k p (m - 1) I U

theorem iterate_ideal_sheaf_op_monotone {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    iterate_ideal_sheaf_op k p I m ≤ iterate_ideal_sheaf_op k p J m :=
  iterated_integral_closure_monotone k p (m - 1) h

theorem iterate_ideal_sheaf_op_extends (I : X.IdealSheafData) (m : ℕ) : I ≤ iterate_ideal_sheaf_op k p I m :=
  le_iterated_integral_closure k p (m - 1) I

def ideal_sheaf_convergence_condition (I : X.IdealSheafData) (m : ℕ) : Prop :=
  iterate_ideal_sheaf_op k p I m * ideal_sheaf_integral_closure k p I ≤ I

theorem ideal_sheaf_convergence_iff (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_convergence_condition k p I m ↔ iterate_ideal_sheaf_op k p I m * ideal_sheaf_integral_closure k p I ≤ I :=
  Iff.rfl

theorem ideal_sheaf_convergence_condition.entropy_subadditive {I : X.IdealSheafData} {m : ℕ}
    (h : ideal_sheaf_convergence_condition k p I m) : iterate_ideal_sheaf_op k p I m * ideal_sheaf_integral_closure k p I ≤ I :=
  h

theorem ideal_sheaf_convergence_backward {I : X.IdealSheafData} {m : ℕ}
    (h : iterate_ideal_sheaf_op k p I m * ideal_sheaf_integral_closure k p I ≤ I) : ideal_sheaf_convergence_condition k p I m :=
  h

end ideal_sheaf_smooth_resolution
