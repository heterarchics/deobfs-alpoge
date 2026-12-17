import Mathlib
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_weighted_sums
import Background.ideal_sheaf_jacobian

universe u

open AlgebraicGeometry CategoryTheory

namespace ideal_sheaf_smooth_resolution

private theorem mem_dvd_list_lcm : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ∣ l.foldr Nat.lcm 1
  | [], w, h => absurd h (by simp)
  | (a :: l), w, h => by
      show w ∣ Nat.lcm a (l.foldr Nat.lcm 1)
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.dvd_lcm_left _ _
      · exact dvd_trans (mem_dvd_list_lcm l w h) (Nat.dvd_lcm_right _ _)

theorem dvd_factorial_2 (m w : ℕ) (hw : 1 ≤ w) (h_wm_formula : w ≤ m) : w ∣ lcm_of_range m :=
  mem_dvd_list_lcm _ w (List.mem_range'_1.mpr ⟨hw, by omega⟩)

private theorem range_lcm_positive :
    ∀ (n s : ℕ), 0 < s → 0 < (List.range' s n).foldr Nat.lcm 1
  | 0, s, _ => Nat.one_pos
  | (n + 1), s, hs => by
      have h := range_lcm_positive n (s + 1) (by omega)
      show 0 < Nat.lcm s ((List.range' (s + 1) n).foldr Nat.lcm 1)
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

theorem lcm_of_range_positivity (m : ℕ) : 0 < lcm_of_range m :=
  range_lcm_positive m 1 Nat.one_pos

private theorem ennat_not_succ_le_implies_le {a : ℕ∞} {s : ℕ}
    (h : ¬ (((s + 1 : ℕ)) : ℕ∞) ≤ a) : a ≤ (s : ℕ∞) := by
  rcases eq_or_ne a ⊤ with rfl | kernel_nonzero
  · exact absurd le_top h
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp kernel_nonzero
    have hn : ¬ (s + 1 ≤ n) := fun hh => h (by exact_mod_cast hh)
    have hns : n ≤ s := by omega
    exact_mod_cast hns

theorem additive_split_property_proof : additive_split_property.{u} := by
  intro k hk hchar infimum_bound X p hsmooth hft I m hm hmax r t ht
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ideal_sheaf_power_supremum_ideal_eval, ideal_sheaf_power_supremum_ideal_eval,
    ideal_sheaf_power_supremum_ideal_eval]
  exact @ideal_mul_additivity k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m (lcm_of_range m)
    (lcm_of_range_positivity m) (fun w hw1 exists_lift_with_decomposition => dvd_factorial_2 m w hw1 exists_lift_with_decomposition) r t ht

theorem power_identity_property_proof : power_identity_property.{u} := by
  intro k hk hchar infimum_bound X p hsmooth hft I m hm hmax r hr j hj
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, ideal_sheaf_power_supremum_ideal_eval, ideal_sheaf_power_supremum_ideal_eval]
  exact @ideal_pow_as_scaled_argument k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m (lcm_of_range m)
    (lcm_of_range_positivity m) (fun w hw1 exists_lift_with_decomposition => dvd_factorial_2 m w hw1 exists_lift_with_decomposition) r hr j hj

theorem exponent_inequality_property_proof : exponent_inequality_property.{u} := by
  intro k hk hchar infimum_bound X p hsmooth hft I m hm hmax r hr i hi
  refine Scheme.IdealSheafData.le_def.mpr ?_
  intro U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Pi.pow_apply, iterated_integral_closure_ideal_apply, ideal_sheaf_power_supremum_ideal_eval]
  exact @ideal_binomial_coefficient_bound k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m
    (lcm_of_range m) (lcm_of_range_positivity m) (fun w hw1 exists_lift_with_decomposition => dvd_factorial_2 m w hw1 exists_lift_with_decomposition) r hr i hi

theorem invariant_preservation_property_proof : invariant_preservation_property.{u} := by
  intro k hk hchar infimum_bound X p hsmooth hft I m hm hmax s hs
  have hC := boundary_ideal_identity_main_result k X p I m hm hmax s hs
  refine ⟨?_, ?_⟩
  · have hA := support_truncation_equals_order_locus k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) hs
    have hB := support_truncation_equals_order_locus k p I hm
    rw [← hA, hC]
    exact hB
  · intro x
    have h_ideal_sheaf_4 : ideal_sheaf_order I x ≤ (m : ℕ∞) := hmax.invariant_preservation_second x
    have hx2 : x ∉ ideal_sheaf_vanishing_set I (m + 1) := by
      rw [ideal_sheaf_vanishing_set_mem]
      intro hcon
      have hle := le_trans hcon h_ideal_sheaf_4
      have hmm : m + 1 ≤ m := by exact_mod_cast hle
      omega
    have hcs : ideal_sheaf_vanishing_set (iterated_integral_closure k p (m - 1) I) ((m + 1) - (m - 1))
        = ideal_sheaf_vanishing_set I (m + 1) := support_truncation_shift k p I (by omega)
    have ha : ¬ (((2 : ℕ) : ℕ∞) ≤ ideal_sheaf_order (iterated_integral_closure k p (m - 1) I) x) := by
      rw [← ideal_sheaf_vanishing_set_mem]
      have h2 : (2 : ℕ) = (m + 1) - (m - 1) := by omega
      rw [h2, hcs]
      exact hx2
    refine ennat_not_succ_le_implies_le ?_
    intro hcon
    have he : 2 + (s - 1) = s + 1 := by omega
    have h1 : (((2 + (s - 1) : ℕ)) : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) x := by
      rw [he]
      exact hcon
    have h2 := order_bound_under_iterated_ideal_transform k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) x 2 (s - 1) h1
    rw [hC] at h2
    exact ha h2

end ideal_sheaf_smooth_resolution
