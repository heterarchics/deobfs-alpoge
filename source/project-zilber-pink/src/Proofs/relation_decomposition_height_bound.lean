import Proofs.local_height_subadditivity_2

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski

namespace rel_decomposition_difference_bounds

private theorem rel_additive_decomposition {T : ring_like_structure_on_relation} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_right_eq_submodule_relation_properties B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _), T.rel_sup_right_eq_submodule_relation_properties, sup_comm B,
    T.rel_sup_of_le_right le_sup_right]

private theorem rel_difference_bound_rel_decomposition_difference_bounds_2 {T : ring_like_structure_on_relation} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := rel_additive_decomposition le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_zero_of_le le_sup_left
  simpa only [zero, add_zero] using translated_relation_scaled_measure.rel_subadditivity_bound B S S' (S' ⊔ W)

end rel_decomposition_difference_bounds

open rel_decomposition_difference_bounds in
theorem summable_log_times_b_implies_local_height_bound (h : summable_log_times_b) : rel_decomposition_difference_bounds := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.conjugate_tau ℓ U' ≤ A.B.conjugate_tau ℓ (U ⊔ U') := (A.B.conjugate_tau ℓ).monotone le_sup_right
  have avg_mono : A.B.conjugate_tau ℓ U ≤ A.B.conjugate_tau ℓ (U ⊔ U') := (A.B.conjugate_tau ℓ).monotone le_sup_left
  have key := rel_difference_bound_rel_decomposition_difference_bounds_2 (S := A.B.conjugate_tau ℓ U) le hc (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule U') (A.B.tate_bound ℓ a (U ⊔ U') ha)
    (A.B.tate_bound ℓ a U' ha)
  have h_rel_ne_infinity : T.rel (A.B.conjugate_tau ℓ (U ⊔ U')) (A.B.conjugate_tau ℓ U ⊔ A.B.conjugate_tau ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_rel_ne_infty : T.rel (A.B.conjugate_tau ℓ U) (A.B.conjugate_tau ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_mono_left_modular_lattice_metric_3 avg_mono _).trans (T.rel_antitone_right_submodule_relation_properties _ le_sup_right))
    exact (A.B.tate_bound ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_rel_ne_infty, h_rel_ne_infinity⟩),
    ENNReal.toReal_add h_rel_ne_infty h_rel_ne_infinity] at key
  rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  exact key

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
