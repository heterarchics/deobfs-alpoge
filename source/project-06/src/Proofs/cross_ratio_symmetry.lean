module

public import Proofs.extremal_norm_evaluation
import Proofs.midpoint_half_sum_decomposition
import Proofs.projective_line_valuation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space combined_element_construction

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace full_equivalence_data
def cross_ratio_def (A B Y : full_equivalence_data a) : ℝ :=
  -inner_product_form (Y.midpoint_def (1 : ZMod p)) (A.midpoint_def (0 : ZMod p) ⊞₂ B.midpoint_def OnePoint.infty)
variable {X Y Z L A B : full_equivalence_data a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem all_four_evals_vanish.distance_nonneg_bounded_linear_combination_extremality (h : all_four_evals_vanish X Y) : 0 ≤ f_zero_distance X Y := by
  have := (Y.point_subspaces_orthogonal zero_ne_infinity).mirror_inner_product_nonpos (X.midpoint_def (1 : ZMod p))
  rw [cross_pairing_formula h zero_ne_one'.symm, cross_pairing_formula h one_ne_infinity.symm] at this
  linarith
theorem Le.distance_monotone_le (h : Le X Y) (hX : all_four_evals_vanish X Z) (hY : all_four_evals_vanish Y Z) : f_zero_distance X Z ≤ f_zero_distance Y Z := by
  obtain ⟨W, hW⟩ := h
  have sep_implies_finite := hW.triangle_mem_left_third hX hY
  rw [hW.f_zero_distance hX sep_implies_finite]
  exact le_add_of_nonneg_right sep_implies_finite.distance_nonneg_bounded_linear_combination_extremality
theorem cross_ratio_independent_of_point (A B Y : full_equivalence_data a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    cross_ratio_def A B Y = -inner_product_form (Y.midpoint_def u) (A.midpoint_def s ⊞₂ B.midpoint_def t) := by
  obtain ⟨g, hg⟩ := triple_interpolation (a := a) zero_ne_infinity zero_ne_one' one_ne_infinity h₁ h₂ h₃
  rw [cross_ratio_def, ← map_preserves_pairing_combined_element_construction (a := a) g, smul_preserves_sup, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem cross_ratio_symm (A B Y : full_equivalence_data a) : cross_ratio_def A B Y = cross_ratio_def B A Y := by
  rw [cross_ratio_independent_of_point B A Y zero_ne_infinity.symm one_ne_infinity zero_ne_one', add2_comm, cross_ratio_def]
theorem cross_ratio_equiv_invariant {A' B' C : full_equivalence_data a} (hA : good_tuple_structure_growth_sequence_moments A C A') (hB : good_tuple_structure_growth_sequence_moments B C B') (hAB : all_four_evals_vanish A B) (Y) :
    cross_ratio_def A' B' Y = cross_ratio_def A B Y := by
  rw [cross_ratio_def, hA.midpoint_def, hB.midpoint_def, sieve_parameter_conditions.equiv_addition_cancel (C.point_subspaces_orthogonal zero_ne_infinity) (triple_product_same_index_combined_element_construction hA.1 zero_ne_infinity)
    (triple_product_cross_index hB.1 zero_ne_infinity), cross_ratio_def]
theorem cross_ratio_scaling (s t : ℝ≥0) (A B Y : full_equivalence_data a) : cross_ratio_def (s • A) (s • B) (t • Y) = s * t * cross_ratio_def A B Y := by
  rw [cross_ratio_def, cross_ratio_def, eval_smul_distrib, eval_smul_distrib, eval_smul_distrib, ← smul_sup_2, smul_distance_invariant]
  ring
theorem cross_ratio_half_distance (h : good_tuple_structure_growth_sequence_moments B Z A) (morphism_evaluation_at_points : all_four_evals_vanish Z Y) : cross_ratio_def A B Y = f_zero_distance Z Y / 2 := by
  rw [cross_ratio_def, h.symm.midpoint_def, sieve_parameter_conditions.relation_descend (B.point_subspaces_orthogonal zero_ne_infinity) (triple_product_same_index_combined_element_construction h.1.symm zero_ne_infinity), dist_symm_normed_cone_structure,
    cross_pairing_formula morphism_evaluation_at_points zero_ne_one']
  ring
theorem cross_ratio_subadditive {A₁ A₂ B₁ B₂} (hA : good_tuple_structure_growth_sequence_moments A₁ A₂ A) (hB : good_tuple_structure_growth_sequence_moments B₁ B₂ B) (h₁₁ : all_four_evals_vanish A₁ B₁)
    (h₁₂ : all_four_evals_vanish A₁ B₂) (h₂₁ : all_four_evals_vanish A₂ B₁) (h₂₂ : all_four_evals_vanish A₂ B₂) (Y) :
    cross_ratio_def A B Y ≤ cross_ratio_def A₁ B₁ Y + cross_ratio_def A₂ B₂ Y := by
  have ne := zero_ne_infinity (p := p)
  rw [cross_ratio_def, cross_ratio_def, cross_ratio_def, hA.midpoint_def, hB.midpoint_def, sieve_parameter_conditions.add_add_comm_cone (A₂.point_subspaces_orthogonal ne) (B₂.point_subspaces_orthogonal ne.symm) (triple_product_same_index_combined_element_construction hA.1 ne)
    (triple_product_cross_index h₂₁.symm ne) (triple_product_cross_index h₁₂ ne.symm) (triple_product_same_index_combined_element_construction hB.1 ne.symm) (triple_product_cross_index h₂₂ ne.symm)]
  linarith [inner_add_le_right (Y.midpoint_def (1 : ZMod p)) (A₁.midpoint_def (0 : ZMod p) ⊞₂ B₁.midpoint_def OnePoint.infty)
    (A₂.midpoint_def (0 : ZMod p) ⊞₂ B₂.midpoint_def OnePoint.infty)]
theorem cross_ratio_subadditive_Y {Y₁ Y₂} (h : good_tuple_structure_growth_sequence_moments Y₁ Y₂ Y) (A B) : cross_ratio_def A B Y ≤ cross_ratio_def A B Y₁ + cross_ratio_def A B Y₂ := by
  rw [cross_ratio_def, cross_ratio_def, cross_ratio_def, h.midpoint_def, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (Y₁.midpoint_def _), dist_symm_normed_cone_structure (Y₂.midpoint_def _)]
  linarith [inner_add_le_right (A.midpoint_def (0 : ZMod p) ⊞₂ B.midpoint_def OnePoint.infty) (Y₁.midpoint_def (1 : ZMod p)) (Y₂.midpoint_def (1 : ZMod p))]
theorem le_criterion (h : all_four_evals_vanish X Z) (hN : cross_ratio_def Z X X ≤ (f_zero_distance Z X - f_zero_distance X X) / 2) : Le X Z := by
  refine independent_of_second_index.le (fun s t u hst transcendence_basis_implies_intermediate_field_generation => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact independent_of_second_index_bound h.symm hst transcendence_basis_implies_intermediate_field_generation (cross_ratio_independent_of_point Z X X hst transcendence_basis_implies_intermediate_field_generation htu ▸ hN)
variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM
theorem good_pair_structure_bounded_linear_combination_extremality.le {P : full_equivalence_data a} (h : good_pair_structure_bounded_linear_combination_extremality X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨le_criterion h.compat (negative_cross_ratio_bound hM h zero_ne_infinity _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [full_equivalence_data.smul_smul_assoc_bounded_linear_combination_extremality_2, mul_inv_cancel₀ hp, full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2]
  have hc : all_four_evals_vanish ((p : ℝ≥0)⁻¹ • P) X := by simpa only [full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (le_criterion hc (negative_cross_ratio_bound_scaled hM (e.symm ▸ h) hc zero_ne_infinity _)).smul p
end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
