module

public import Proofs.extremal_evaluation_infinity
import Proofs.midpoint_convolution_characters
import Proofs.projective_line_degree

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space combined_element_construction

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace full_equivalence_data
def cross_ratio_def (A B Y : full_equivalence_data a) : ℝ :=
  -fin_sum_inclusion (Y.half_sum_def (1 : ZMod p)) (A.half_sum_def (0 : ZMod p) ⊞₂ B.half_sum_def OnePoint.infty)
variable {X Y Z L A B : full_equivalence_data a}
theorem all_four_evals_vanish.nonneg_bounded_linear_combination_extremality (h : all_four_evals_vanish X Y) : 0 ≤ f_zero_distance X Y := by
  linarith [bilinear_form_eval_diff_index h (combined_element_construction.zero_ne_one' (p := p)).symm, bilinear_form_eval_diff_index h infty_ne_one_point.symm,
    antipodal_inner_product_nonpos (Y.distinct_index_orthogonality combined_element_construction.zero_point_ne_infty) (X.half_sum_def ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.monotone_bounded_linear_combination_extremality (h : Le X Y) (hX : all_four_evals_vanish X Z) (hY : all_four_evals_vanish Y Z) : f_zero_distance X Z ≤ f_zero_distance Y Z := by
  obtain ⟨W, hW⟩ := h
  linarith [hW.f_zero_distance hX (hW.sub_left_in hX hY), (hW.sub_left_in hX hY).nonneg_bounded_linear_combination_extremality]

theorem expansion_bounded_linear_combination_extremality (A B Y : full_equivalence_data a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    cross_ratio_def A B Y = -fin_sum_inclusion (Y.half_sum_def u) (A.half_sum_def s ⊞₂ B.half_sum_def t) := by
  obtain ⟨g, hg⟩ := exists_mobius_three_point_mapping (a := a) combined_element_construction.zero_point_ne_infty
    combined_element_construction.zero_ne_one' infty_ne_one_point h₁ h₂ h₃
  rw [cross_ratio_def, ← combined_element_construction.map_preserves_pairing_combined_element_construction g, combined_element_construction.equivariant_map_additive, (hg Y).2.2, (hg A).1, (hg B).2.1]

theorem symmetry_bounded_linear_combination_extremality (A B Y : full_equivalence_data a) : cross_ratio_def A B Y = cross_ratio_def B A Y := by
  rw [expansion_bounded_linear_combination_extremality B A Y combined_element_construction.zero_point_ne_infty.symm infty_ne_one_point combined_element_construction.zero_ne_one', op_commutativity]
  rfl

theorem equivariance_bounded_linear_combination_extremality {A' B' C : full_equivalence_data a} (hA : structured_height_bound A C A') (hB : structured_height_bound B C B')
    (hAB : all_four_evals_vanish A B) (Y) : cross_ratio_def A' B' Y = cross_ratio_def A B Y := by
  simp only [cross_ratio_def]
  rw [hA.half_sum_def, hB.half_sum_def, valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation (C.distinct_index_orthogonality zero_point_ne_infty) (triple_product_same_index_combined_element_construction hA.1 zero_point_ne_infty)
    (triple_product_cross_index hB.1 zero_point_ne_infty)]

theorem homogeneity_bounded_linear_combination_extremality (s t : ℝ≥0) (A B Y : full_equivalence_data a) : cross_ratio_def (s • A) (s • B) (t • Y) = s * t * cross_ratio_def A B Y := by
  simp only [cross_ratio_def, smul_measure_commute, ← box_equivariant, bracket_group_invariant]
  ring

theorem special_value_bounded_linear_combination_extremality (h : structured_height_bound B Z A) (one_point_weighted_sum_probabilistic_independence_bounds : all_four_evals_vanish Z Y) : cross_ratio_def A B Y = f_zero_distance Z Y / 2 := by
  rw [cross_ratio_def, h.half_sum_def, op_commutativity (B.half_sum_def _), valid_params_probabilistic_independence_bounds.of_stab (B.distinct_index_orthogonality zero_point_ne_infty)
    (triple_product_same_index_combined_element_construction h.1.symm zero_point_ne_infty), hermitian_trace_form_symmetric, bilinear_form_eval_diff_index one_point_weighted_sum_probabilistic_independence_bounds combined_element_construction.zero_ne_one']
  ring

theorem subadditivity_bounded_linear_combination_extremality {A₁ A₂ B₁ B₂} (hA : structured_height_bound A₁ A₂ A) (hB : structured_height_bound B₁ B₂ B)
    (h₁₁ : all_four_evals_vanish A₁ B₁) (h₁₂ : all_four_evals_vanish A₁ B₂) (h₂₁ : all_four_evals_vanish A₂ B₁) (h₂₂ : all_four_evals_vanish A₂ B₂) (Y) :
    cross_ratio_def A B Y ≤ cross_ratio_def A₁ B₁ Y + cross_ratio_def A₂ B₂ Y := by
  simp only [cross_ratio_def]
  rw [hA.half_sum_def, hB.half_sum_def, valid_params_probabilistic_independence_bounds.parallelogram_law_multilinear_form_constructions (A₂.distinct_index_orthogonality zero_point_ne_infty) (B₂.distinct_index_orthogonality zero_point_ne_infty.symm)
    (triple_product_same_index_combined_element_construction hA.1 zero_point_ne_infty) (triple_product_cross_index h₂₁.symm zero_point_ne_infty) (triple_product_cross_index h₁₂ zero_point_ne_infty.symm)
    (triple_product_same_index_combined_element_construction hB.1 zero_point_ne_infty.symm) (triple_product_cross_index h₂₂ zero_point_ne_infty.symm)]
  exact (neg_le_neg (additive_pairing _ _ _)).trans_eq (neg_add _ _)

theorem subadditivity_of_measure_bounded_linear_combination_extremality {Y₁ Y₂} (h : structured_height_bound Y₁ Y₂ Y) (A B) : cross_ratio_def A B Y ≤ cross_ratio_def A B Y₁ + cross_ratio_def A B Y₂ := by
  simp only [cross_ratio_def, h.half_sum_def, hermitian_trace_form_symmetric _ (A.half_sum_def _ ⊞₂ _)]
  exact (neg_le_neg (additive_pairing _ _ _)).trans_eq (neg_add _ _)

theorem le_of_measure_bound (h : all_four_evals_vanish X Z) (hN : cross_ratio_def Z X X ≤ (f_zero_distance Z X - f_zero_distance X X) / 2) : Le X Z := by
  refine constant_on_slice.le (fun s t u hst transcendence_basis_implies_intermediate_field_generation => ?_) h.symm
  by_cases htu : t = u
  · rw [htu]
  exact constant_on_slice_from_inequality h.symm hst transcendence_basis_implies_intermediate_field_generation (expansion_bounded_linear_combination_extremality Z X X hst transcendence_basis_implies_intermediate_field_generation htu ▸ hN)

variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1)
include hM
theorem good_pair_structure_bounded_linear_combination_extremality.le {P : full_equivalence_data a} (h : good_pair_structure_bounded_linear_combination_extremality X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hP : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [smul_smul_assoc_bounded_linear_combination_extremality_3, mul_inv_cancel₀ hp, one_smul_eq_bounded_linear_combination_extremality_3]
  have hc : all_four_evals_vanish ((p : ℝ≥0)⁻¹ • P) X := by simpa [one_smul_eq_bounded_linear_combination_extremality_3] using h.compat.symm.smul _ 1
  refine ⟨le_of_measure_bound h.compat (height_bound_via_pair_difference hM h zero_point_ne_infty _), ?_⟩
  simpa only [hP] using
    (le_of_measure_bound hc (height_bound_scaled_curve_pair hM (hP.symm ▸ h) hc zero_point_ne_infty _)).smul (p : ℝ≥0)

end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
