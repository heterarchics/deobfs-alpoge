import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.koszul_transition_maps
import Background.closed_immersion_pullback
import Background.pullback_torsion_data
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

def ideal_pullback_compatibility : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), normalized_blowup π Z →
      ∀ x' : ↥X', x' ∉ (ideal_sheaf_data_comap π Z).support →
        ∀ A : T.scheme.IdealSheafData, ideal_sheaf_order (A.comap π) x' = ideal_sheaf_order A (π x')

theorem ideal_pullback_compat_from_hypothesis (h : boundary_theory_class.{u}) :
    ideal_pullback_compatibility.{u} :=
  h.field_cond

theorem support_inclusion_under_pullback (h_geom_sum : ideal_pullback_compatibility.{u})
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : normalized_blowup π Z)
    (J : T.scheme.IdealSheafData) (μ : ℕ)
    (morphism_evaluation_at_points : (↑Z.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set J μ)
    (J' : X'.IdealSheafData)
    (hJ' : ideal_sheaf_data_comap π Z ^ μ * J' = J.comap π)
    (c : ℕ) (hc : c ≤ μ) :
    ideal_sheaf_vanishing_set J' c ⊆ ⇑π ⁻¹' ideal_sheaf_vanishing_set J c := by
  intro x' hx'
  rw [Set.mem_preimage, ideal_sheaf_vanishing_set_mem]
  by_cases hE : x' ∈ (ideal_sheaf_data_comap π Z).support
  · have hmem : x' ∈ (↑(Z.comap π).support : Set ↥X') := by
      rw [← ideal_sheaf_data_comap_eq π Z]
      exact hE
    have h_pi_mem_support : π x' ∈ (↑Z.support : Set ↥T.scheme) := by
      simpa [AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff] using hmem
    have h2 : (μ : ℕ∞) ≤ ideal_sheaf_order J (π x') := (ideal_sheaf_vanishing_set_mem J μ (π x')).1 (morphism_evaluation_at_points h_pi_mem_support)
    exact le_trans (by exact_mod_cast hc) h2
  · have h1 : ideal_sheaf_order (J.comap π) x' = ideal_sheaf_order J (π x') := h_geom_sum T hT X' π Z hπ x' hE J
    have h2 := ideal_sheaf_order_mul_le_add (ideal_sheaf_data_comap π Z ^ μ) J' x'
    rw [hJ', h1] at h2
    have h3 : (c : ℕ∞) ≤ ideal_sheaf_order J' x' := (ideal_sheaf_vanishing_set_mem J' c x').1 hx'
    exact le_trans h3 (le_trans le_add_self h2)

private theorem transition_map_refl {X : Scheme.{u}} (s : blowup_sequence X) {i : ℕ} (h : i ≤ i)
    (x : ↥(s.blowup_sequence_term i)) : s.alg_indep_elim h x = x :=
  congrFun (congrArg (fun f : s.blowup_sequence_term i ⟶ s.blowup_sequence_term i => (f : ↥(s.blowup_sequence_term i) → ↥(s.blowup_sequence_term i)))
    (s.cosimplicial_object_transition_refl_id h)) x

private theorem transition_map_comp {X : Scheme.{u}} (s : blowup_sequence X) {i j l : ℕ} (hij : i ≤ j)
    (hjl : j ≤ l) (x : ↥(s.blowup_sequence_term l)) :
    s.alg_indep_elim hij (s.alg_indep_elim hjl x) = s.alg_indep_elim (hij.trans hjl) x := by
  have h := s.cosimplicial_object_transition_compose hij hjl
  calc s.alg_indep_elim hij (s.alg_indep_elim hjl x) = (s.alg_indep_elim hjl ≫ s.alg_indep_elim hij) x := rfl
    _ = s.alg_indep_elim (hij.trans hjl) x := by rw [h]

namespace tower_with_ideal_data

theorem ideal_preimage_step_containment (h_geom_sum : ideal_pullback_compatibility.{u})
    (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism)
    (complex_sign_to_zmod2 : ∀ i ≤ s.toblowup_sequence.length, (T.step_three s i).good_hypotheses)
    (i : ℕ) (hi : i < s.toblowup_sequence.length) (c : ℕ) (hc : c ≤ T.mult) :
    ideal_sheaf_vanishing_set (s.ideal (i + 1)) c ⊆
      ⇑(s.toblowup_sequence.blowup_sequence_step i) ⁻¹' ideal_sheaf_vanishing_set (s.ideal i) c := by
  have tendsto_v := complex_sign_to_zmod2 i (le_of_lt hi)
  exact support_inclusion_under_pullback h_geom_sum (T.step_three s i) tendsto_v
    (s.toblowup_sequence.center i) (s.toblowup_sequence.blowup_sequence_term (i + 1)) (s.toblowup_sequence.blowup_sequence_step i)
    (s.toblowup_sequence.cosimplicial_object_succ_center_commutative i hi) (s.ideal i) T.mult (s.h_tower_cond i hi)
    (s.ideal (i + 1)) (s.tower_index_bound i hi) c hc

theorem ideal_preimage_general_containment (h_geom_sum : ideal_pullback_compatibility.{u})
    (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism)
    (complex_sign_to_zmod2 : ∀ i ≤ s.toblowup_sequence.length, (T.step_three s i).good_hypotheses)
    (c : ℕ) (hc : c ≤ T.mult) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ s.toblowup_sequence.length) :
    ideal_sheaf_vanishing_set (s.ideal j) c ⊆ ⇑(s.toblowup_sequence.alg_indep_elim hij) ⁻¹' ideal_sheaf_vanishing_set (s.ideal i) c := by
  revert hj
  induction j, hij using Nat.le_induction with
  | base =>
      intro _ x hx
      rw [Set.mem_preimage, transition_map_refl]
      exact hx
  | succ j hij ih =>
      intro hj1
      have h_j_lt_w : j < s.toblowup_sequence.length := Nat.lt_of_succ_le hj1
      have reduce_polynomial_identity_to_S := ideal_preimage_step_containment h_geom_sum T s complex_sign_to_zmod2 j h_j_lt_w c hc
      have ih_result_6 := ih (le_of_lt h_j_lt_w)
      intro x hx
      rw [Set.mem_preimage]
      have h1 : s.toblowup_sequence.blowup_sequence_step j x ∈ ideal_sheaf_vanishing_set (s.ideal j) c := reduce_polynomial_identity_to_S hx
      have h2 : s.toblowup_sequence.alg_indep_elim hij (s.toblowup_sequence.blowup_sequence_step j x) ∈
          ideal_sheaf_vanishing_set (s.ideal i) c := ih_result_6 h1
      rw [s.toblowup_sequence.cosimplicial_object_succ_transition j, transition_map_comp] at h2
      exact h2

end tower_with_ideal_data

end ideal_sheaf_smooth_resolution
