module

public import Proofs.weight_convexity_linearity
public import Proofs.increment_density_monotone

@[expose] public section

open scoped ENNReal

noncomputable section

namespace entropy_decomposition_determinant.translated_relation_scaled_measure
open ring_like_structure_on_relation scaled_increment_density

variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem rel_shift_finite (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.shift_join φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (relation_finite_under_power ho hφ) (T.rel_antimono_right S le_sup_right)

theorem rel_triangle_inequality_translated_relation_scaled_measure_2 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.shift_join φ Z) ≤ T.rel X (T.shift_join φ Y) + T.rel Y (T.shift_join φ Z) := by
  refine (T.rel_triangle_inequality_modular_lattice_metric_3 X (T.shift_join φ Y) _).trans_eq (congrArg _ ?_)
  rw [shift_join, sup_comm]
  exact T.rel_sup_left_simplify le_sup_right Y

theorem rel_subadditivity_via_join (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.rel_triangle_inequality_modular_lattice_metric_3 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.rel_modular_inequality_submodule_relation_properties_2 S S' X)))

private theorem rel_meet_inequality (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle_inequality_modular_lattice_metric_3 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf_eq_rel, add_comm]
  exact add_le_add (T.rel_meet_le X Y Y') le_rfl

private theorem rel_of_linear_weight (h : T.approximation_data_structure_dual_basis_and_approximation S) (hφ : 0 ≤ φ) :
    T.rel S (T.power_2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.rank_in_subset S) := by
  rw [← rel_scaled_eq h.2.1 hφ, (linear_iff_weight_is_linear h.1 h.2.1).1 h φ hφ]

private theorem index_nonneg (S : T.Sub ι) : 0 ≤ T.rank_in_subset S := ENNReal.toReal_nonneg

private theorem rel_scaled_modular_identity (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') (hB : T.approximation_data_structure_dual_basis_and_approximation B)
    (rk : T.rank_in_subset B + T.rank_in_subset (S ⊓ S') = T.rank_in_subset S + T.rank_in_subset S') (hφ : 0 ≤ φ) :
    T.rel B (T.power_2 φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.power_2 φ (T.o.pow ι)) =
      T.rel S (T.power_2 φ (T.o.pow ι)) + T.rel S' (T.power_2 φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (index_nonneg X)
  rw [rel_of_linear_weight h hφ, rel_of_linear_weight h' hφ, rel_of_linear_weight hB hφ, rel_of_linear_weight (h.combine_2 h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem rel_scaled_meet_bound (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') (hB : T.approximation_data_structure_dual_basis_and_approximation B)
    (rk : T.rank_in_subset B + T.rank_in_subset (S ⊓ S') = T.rank_in_subset S + T.rank_in_subset S') (hφ : 0 ≤ φ) :
    T.rel (T.shift_join φ S ⊓ T.shift_join φ S') (T.shift_join φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := rel_scaled_additivity_over_intermediate (S := T.shift_join φ S ⊓ T.shift_join φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have val_add_lattice := T.rel_modular_law_pair (A := T.shift_join φ S) (B := T.shift_join φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, shift_join, shift_join, T.rel_sup_right, T.rel_sup_right, ← sup_sup_distrib_right, T.rel_sup_right,
    ← rel_scaled_modular_identity h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (relation_finite_under_power (h.combine_2 h').2.1 hφ)] at val_add_lattice
  have triangle := T.rel_triangle_inequality_modular_lattice_metric_3 B (S ⊔ S') (T.power_2 φ (T.o.pow ι))
  rw [val_add_lattice, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (relation_finite_under_power (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem rel_scaled_meet_subadditive_translated_relation_scaled_measure_2 (h : T.approximation_data_structure_dual_basis_and_approximation S) (h' : T.approximation_data_structure_dual_basis_and_approximation S') (hB : T.approximation_data_structure_dual_basis_and_approximation B)
    (rk : T.rank_in_subset B + T.rank_in_subset (S ⊓ S') = T.rank_in_subset S + T.rank_in_subset S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.shift_join φ (S ⊓ S')) ≤ T.rel X (T.shift_join φ S) + T.rel X (T.shift_join φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle_inequality_modular_lattice_metric_3 X (T.shift_join φ S ⊓ T.shift_join φ S') _).trans
    (add_le_add (rel_meet_inequality X _ _) (rel_scaled_meet_bound h h' hB rk hφ))

theorem scaled_sub_below_bound (h' : T.approximation_data_structure_dual_basis_and_approximation S') (hB : T.approximation_data_structure_dual_basis_and_approximation B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.rank_in_subset B - T.rank_in_subset S')) ≤ T.rel S (T.shift_join φ S') + T.rel B (S ⊔ S') := by
  have split := rel_scaled_additivity_over_intermediate le φ
  rw [rel_of_linear_weight hB hφ, rel_of_linear_weight h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (index_nonneg S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.shift_join φ S') = 0 := T.rel_eq_zero_of_le_modular_lattice_metric le_sup_left
  simpa only [zero, add_zero] using rel_subadditivity_via_join B S S' (T.shift_join φ S')

end entropy_decomposition_determinant.translated_relation_scaled_measure
