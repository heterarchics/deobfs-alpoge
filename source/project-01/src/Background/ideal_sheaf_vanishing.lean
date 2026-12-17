import Mathlib
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.stalk_ideal_transform
import Background.ideal_sheaf_power_iteration

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ideal_sheaf_smooth_resolution

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
  (I : X.IdealSheafData) (m : ℕ)

theorem valued_at_least_m_or_zero
    (h : ideal_sheaf_power_condition k p I m) (x : X) :
    ideal_sheaf_order I x = 0 ∨ (m : ℕ∞) ≤ ideal_sheaf_order I x := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · right
    simp
  have hm1 : 1 ≤ m := hpos
  by_cases h0 : ideal_sheaf_order I x = 0
  · exact Or.inl h0
  right
  have hlt : m - 1 < m := by omega
  have hle : iterated_integral_closure k p (m - 1) I ^ m ≤ I ^ (m - (m - 1)) :=
    ideal_sheaf_power_condition.two_pow_q_le_C k p h hlt
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub, pow_one] at hle
  have add_order_eq_n_2 : ideal_sheaf_order I x ≤ ideal_sheaf_order (iterated_integral_closure k p (m - 1) I ^ m) x :=
    ideal_sheaf_order_antitone hle x
  rw [order_function_power k p (iterated_integral_closure k p (m - 1) I) m x] at add_order_eq_n_2
  have kernel_nonzero : ideal_sheaf_order (iterated_integral_closure k p (m - 1) I) x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at add_order_eq_n_2
    exact h0 (le_antisymm add_order_eq_n_2 (by exact zero_le))
  have hmem : x ∈ (iterated_integral_closure k p (m - 1) I).support := by
    by_contra hc
    exact kernel_nonzero ((multiplicity_zero_iff_not_support _ x).mpr hc)
  have heq := support_truncation_equals_order_locus k p I hm1
  have hx : x ∈ ideal_sheaf_vanishing_set I m := by
    rw [← heq]
    exact hmem
  exact (ideal_sheaf_vanishing_set_mem I m x).mp hx

theorem level_set_stabilizes
    (h : ideal_sheaf_power_condition k p I m) (hm : 1 ≤ m) :
    ideal_sheaf_vanishing_set I m = ideal_sheaf_vanishing_set I 1 := by
  apply Set.Subset.antisymm
  · exact ideal_sheaf_vanishing_antitone I hm
  · intro x hx
    rw [ideal_sheaf_vanishing_set_mem] at hx ⊢
    rcases valued_at_least_m_or_zero k p I m h x with h0 | h0
    · rw [h0] at hx
      simp at hx
    · exact h0

theorem level_set_eq_support
    (h : ideal_sheaf_power_condition k p I m) (hm : 1 ≤ m) :
    ideal_sheaf_vanishing_set I m = (I.support : Set X) := by
  ext x
  rw [ideal_sheaf_vanishing_set_mem]
  constructor
  · intro hx
    have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order I x := le_trans (by exact_mod_cast hm) hx
    exact (multiplicity_pos_iff_support I x).mp h1
  · intro hx
    have hx' : x ∈ I.support := hx
    have kernel_nonzero : ideal_sheaf_order I x ≠ 0 := fun h0 =>
      (multiplicity_zero_iff_not_support I x).mp h0 hx'
    rcases valued_at_least_m_or_zero k p I m h x with h0 | h0
    · exact absurd h0 kernel_nonzero
    · exact h0

theorem support_points_val_ge_m
    (h : ideal_sheaf_power_condition k p I m) {x : X} (hx : x ∈ I.support) :
    (m : ℕ∞) ≤ ideal_sheaf_order I x := by
  rcases valued_at_least_m_or_zero k p I m h x with h0 | h0
  · exact absurd ((multiplicity_zero_iff_not_support I x).mp h0) (by exact fun hc => hc hx)
  · exact h0

theorem support_mem_level_set
    (h : ideal_sheaf_power_condition k p I m) {x : X} (hx : x ∈ I.support) :
    x ∈ ideal_sheaf_vanishing_set I m :=
  (ideal_sheaf_vanishing_set_mem I m x).mpr (support_points_val_ge_m k p I m h hx)

theorem support_subset_level_set
    (h : ideal_sheaf_power_condition k p I m) :
    (I.support : Set X) ⊆ ideal_sheaf_vanishing_set I m :=
  fun _ hx => support_mem_level_set k p I m h hx

end ideal_sheaf_smooth_resolution
