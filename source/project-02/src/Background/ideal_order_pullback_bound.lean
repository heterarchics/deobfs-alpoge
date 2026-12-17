import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_scheme_properties
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem enat_le_nat_iff (a : ℕ∞) (m : ℕ) :
    a ≤ (m : ℕ∞) ↔ ¬ ((m + 1 : ℕ) : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans le_top h
        have h2 : m + 1 ≤ m := by exact_mod_cast h1
        omega
      · exact fun h => h le_top
  | coe n =>
      constructor
      · intro h h'
        have h1 : n ≤ m := by exact_mod_cast h
        have h2 : m + 1 ≤ n := by exact_mod_cast h'
        omega
      · intro h
        have h2 : n ≤ m := by
          by_contra hc
          exact h (by exact_mod_cast (by omega : m + 1 ≤ n))
        exact_mod_cast h2

theorem order_function_le_iff_notin {X : Scheme.{u}} (I : X.IdealSheafData) (m : ℕ)
    (x : X) :
    ideal_sheaf_order I x ≤ (m : ℕ∞) ↔ x ∉ ideal_sheaf_vanishing_set I (m + 1) := by
  rw [ideal_sheaf_vanishing_set_mem]
  exact enat_le_nat_iff (ideal_sheaf_order I x) m

theorem support_iff_order_bound (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    x ∉ (iterated_integral_closure k p m I).support ↔ ideal_sheaf_order I x ≤ (m : ℕ∞) := by
  have h0 := support_truncation_equals_order_locus k p I (m := m + 1) (hm := by omega)
  rw [Nat.add_sub_cancel] at h0
  have hiff : x ∈ (iterated_integral_closure k p m I).support ↔ x ∈ ideal_sheaf_vanishing_set I (m + 1) := by
    rw [← SetLike.mem_coe, h0]
  rw [order_function_le_iff_notin, hiff]

theorem jet_fiber_top_iff_order_bound (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (x : X) :
    stalk_ideal (iterated_integral_closure k p m I) x = ⊤ ↔ ideal_sheaf_order I x ≤ (m : ℕ∞) := by
  rw [← support_iff_order_bound k p I m x,
    mem_support_iff_stalk_ne_top]
  simp

theorem order_bound_pullback (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ideal_sheaf_order I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    ideal_sheaf_order (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition morphism_evaluation_at_points hπ
  have h1 : stalk_ideal (iterated_integral_closure k p m I) (π.base x₁) = ⊤ :=
    (jet_fiber_top_iff_order_bound k p I m (π.base x₁)).2 hz
  have h2 : (iterated_integral_closure k p m I).comap π ≤
      ideal_sheaf_data_comap π Z ^ (m - m) *
        iterated_integral_closure k (π ≫ p) m (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) :=
    smooth_composition_under_vanishing_conditions k p π Z E morphism_evaluation_at_points hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : stalk_ideal ((iterated_integral_closure k p m I).comap π) x₁ = ⊤ := by
    rw [ideal_sheaf_comap_stalk_eq, h1, Ideal.map_top]
  have h4 := stalk_ideal_monotone h2 x₁
  rw [h3, top_le_iff] at h4
  exact (jet_fiber_top_iff_order_bound k (π ≫ p)
    (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) m x₁).1 h4

theorem pullback_order_bound_at_point (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (x₁ : X₁) (hx₁ : ideal_sheaf_order I (π.base x₁) ≤ (m : ℕ∞)) :
    ideal_sheaf_order (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  order_bound_pullback k p π Z E morphism_evaluation_at_points hπ I m hI (π.base x₁) hx₁ x₁ rfl

theorem pullback_order_bound_strict_complement (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ¬ (((m + 1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order I z)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    ideal_sheaf_order (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  order_bound_pullback k p π Z E morphism_evaluation_at_points hπ I m hI z
    ((order_function_le_iff_notin I m z).2 hz) x₁ hx₁

theorem pullback_order_bound_eventually (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : ∀ᶠ y in nhds z, ideal_sheaf_order I y ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    ideal_sheaf_order (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  order_bound_pullback k p π Z E morphism_evaluation_at_points hπ I m hI z hz.self_of_nhds x₁ hx₁

theorem pullback_order_bound_global (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ∀ x : X, ideal_sheaf_order I x ≤ (m : ℕ∞)) (x₁ : X₁) :
    ideal_sheaf_order (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) x₁ ≤ (m : ℕ∞) :=
  order_bound_pullback k p π Z E morphism_evaluation_at_points hπ I m hI (π.base x₁) (h (π.base x₁)) x₁ rfl

theorem pullback_nonvanishing_locus_subset (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) :
    ideal_sheaf_vanishing_set (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) (m + 1) ⊆
      ⇑π.base ⁻¹' ideal_sheaf_vanishing_set I (m + 1) := by
  intro x₁ hx₁
  by_contra hz
  rw [Set.mem_preimage, ideal_sheaf_vanishing_set_mem] at hz
  have h := pullback_order_bound_strict_complement k p π Z E morphism_evaluation_at_points hπ I m hI
    (π.base x₁) hz x₁ rfl
  rw [ideal_sheaf_vanishing_set_mem] at hx₁
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hx₁ h
  have hcontra : m + 1 ≤ m := by exact_mod_cast hle
  omega

theorem pullback_nonvanishing_locus_empty (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (morphism_evaluation_at_points : locally_generated_by_chart p Z E) (hπ : normalized_blowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (h : ideal_sheaf_vanishing_set I (m + 1) = (∅ : Set X)) :
    ideal_sheaf_vanishing_set (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z I m hπ hI) (m + 1) = (∅ : Set X₁) := by
  apply Set.eq_empty_of_subset_empty
  intro x₁ hx₁
  have hx' := pullback_nonvanishing_locus_subset k p π Z E morphism_evaluation_at_points hπ I m hI hx₁
  rw [h, Set.preimage_empty] at hx'
  exact hx'

end ideal_sheaf_smooth_resolution
