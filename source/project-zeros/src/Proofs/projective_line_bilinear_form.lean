module

public import Proofs.cross_ratio_properties
public import Proofs.cocycle_interpolation_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}

theorem three_elements_card : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (by rw [ZMod.card])
theorem p_at_least_two : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
theorem exists_distinct_point (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, three_elements_card]; omega) :
      ({s, t} : Finset _).card < Finset.univ.card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩
theorem one_point_zmod_has_three_distinct_elements (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, hst, -⟩ := exists_distinct_point s s
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, htu⟩ := exists_distinct_point s t
  exact ⟨t, u, hst, transcendence_basis_implies_intermediate_field_generation, htu⟩
theorem sum_over_equals_indexed_sum (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [three_elements_card]

variable {X Y Z L : full_equivalence_data a}

theorem inner_product_symmetry_inner_product_convergence (X Y : full_equivalence_data a) : f_zero_distance X Y = f_zero_distance Y X := inner_symm_normed_cone_structure _ _
theorem bilinear_form_bilinear_collinear_betweenness_and_frame_decomposition_3 (s t : ℝ≥0) (X Y : full_equivalence_data a) :
    f_zero_distance (s • X) (t • Y) = s * t * f_zero_distance X Y := smul_invariant_dist s t (X.f 0) (Y.f 0)
theorem inner_smul_left_inner_product_convergence (s : ℝ≥0) (X Y : full_equivalence_data a) : f_zero_distance (s • X) Y = s * f_zero_distance X Y :=
  inner_smul_left_nnreal s (X.f 0) (Y.f 0)
theorem inner_smul_right_inner_product_convergence (t : ℝ≥0) (X Y : full_equivalence_data a) : f_zero_distance X (t • Y) = t * f_zero_distance X Y :=
  inner_smul_right_normed_cone_structure t (X.f 0) (Y.f 0)
theorem tendsto_inner_diag (X : full_equivalence_data a) : f_zero_distance X X = norm_from_origin (X.f 0) ^ 2 := norm_sq_eq_sq_norm _
theorem bilinear_form_eval_same_index (h : all_four_evals_vanish X Y) (s) : inner_product_form (X.half_sum_def s) (Y.half_sum_def s) = f_zero_distance X Y / 2 := by
  classical
  rw [h.equivalent_pair_inner_product_formula, if_pos rfl]
theorem bilinear_form_eval_diff_index (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) :
    inner_product_form (X.half_sum_def s) (Y.half_sum_def t) = -f_zero_distance X Y / 2 := by
  classical
  rw [h.equivalent_pair_inner_product_formula, if_neg hst]
theorem norm_squared_half_of_f_zero (X : full_equivalence_data a) (s) : norm_from_origin (X.half_sum_def s) ^ 2 = f_zero_distance X X / 2 := by
  rw [← norm_sq_eq_sq_norm]
  exact bilinear_form_eval_same_index X.reflexive_bounded_linear_combination_extremality s
theorem triple_product_same_index_combined_element_construction (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) : valid_params_probabilistic_independence_bounds (Y.half_sum_def s) (Y.half_sum_def t) (X.half_sum_def s) := by
  rw [valid_params_probabilistic_independence_bounds, bilinear_form_eval_same_index h, bilinear_form_eval_diff_index h hst]
  ring
theorem dist_squared_halved (h : all_four_evals_vanish X Y) (s) :
    dist (X.half_sum_def s) (Y.half_sum_def s) ^ 2 = (f_zero_distance X X + f_zero_distance Y Y - 2 * f_zero_distance X Y) / 2 := by
  rw [dist_sq_expansion_normed_cone_structure, norm_squared_half_of_f_zero, norm_squared_half_of_f_zero, bilinear_form_eval_same_index h]
  ring
theorem distance_independent_of_point (h : all_four_evals_vanish X Y) (s t) :
    dist (X.half_sum_def s) (Y.half_sum_def s) = dist (X.half_sum_def t) (Y.half_sum_def t) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_squared_halved h, dist_squared_halved h])

variable [Algebra (ZMod p) K]

def approximation_step_frobenius_approximation_convergence (X : full_equivalence_data a) (v : OnePoint K) : M.F := X.half_sum_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)

theorem proj_eval_eq (X : full_equivalence_data a) (s) : approximation_step_frobenius_approximation_convergence X (onepoint_embedding_zmodp_to_k p s) = X.half_sum_def s := by
  rw [approximation_step_frobenius_approximation_convergence, Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective]
variable [Infinite K] [CharP K p] [PerfectRing K p]

def to_multilinear_map (X : full_equivalence_data a) : linear_recurrence_and_polynomial_bounds p M := complex_place_gaussian_factor p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (approximation_step_frobenius_approximation_convergence X)

def extremal_defect_value (X : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) : ℝ := martingale_type_via_monotone_linear_growth.divisibility_relation (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (approximation_step_frobenius_approximation_convergence X) η

theorem as_sum_minus_const (X : full_equivalence_data a) (η : linear_recurrence_and_polynomial_bounds p M) :
    extremal_defect_value X η = ∑ s, martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k p s) (X.half_sum_def s) η - η.sup_value := by
  rw [extremal_defect_value, martingale_type_via_monotone_linear_growth.divisibility_relation, Finset.sum_map]
  simp only [proj_eval_eq]
theorem eq_star (X : full_equivalence_data a) (t) : (to_multilinear_map X).support_pair t = X.star 1 t := by
  simp [to_multilinear_map, limit_component_identity, full_equivalence_data.star, evaluate_at_infty]
  rfl
theorem lifted_sum_norm_squared (X : full_equivalence_data a) : norm_from_origin (to_multilinear_map X) = X.S := by
  rw [full_equivalence_data.S, ← eq_star, martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]
theorem quadratic_form_optimality_evaluation (X : full_equivalence_data a) : martingale_type_via_monotone_linear_growth.quadratic_form_optimality_structure (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) (approximation_step_frobenius_approximation_convergence X) (to_multilinear_map X) :=
  limit_satisfies_property p _ _
theorem norm_le_total_norm (X : full_equivalence_data a) {η : linear_recurrence_and_polynomial_bounds p M} (h : η.martingale_integrable) : extremal_defect_value X η ≤ inner_product_form η (to_multilinear_map X) :=
  (quadratic_form_optimality_evaluation X).le η h
theorem self_equals_S_squared_collinear_betweenness_and_frame_decomposition_3 (X : full_equivalence_data a) : extremal_defect_value X (to_multilinear_map X) = X.S ^ 2 :=
  lifted_sum_norm_squared X ▸ (quadratic_form_optimality_evaluation X).eq
theorem S_squared_difference_bound {R : full_equivalence_data a} (h : all_four_evals_vanish X R) :
    X.S ^ 2 - R.S ^ 2 - 2 * (extremal_defect_value X (to_multilinear_map R) - extremal_defect_value R (to_multilinear_map R)) ≤
      2 * ((p + 1) * dist (X.half_sum_def OnePoint.infty) (R.half_sum_def OnePoint.infty)) ^ 2 := by
  have e := ((quadratic_form_optimality_evaluation R).S_squared_difference_bound (quadratic_form_optimality_evaluation X)).2
  have hs : ∑ s, dist (approximation_step_frobenius_approximation_convergence R (onepoint_embedding_zmodp_to_k p s)) (approximation_step_frobenius_approximation_convergence X (onepoint_embedding_zmodp_to_k p s)) =
      (p + 1) * dist (X.half_sum_def OnePoint.infty) (R.half_sum_def OnePoint.infty) := by
    rw [← sum_over_equals_indexed_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [proj_eval_eq, proj_eval_eq, dist_comm, distance_independent_of_point h]
  rw [Finset.sum_map, hs, lifted_sum_norm_squared, lifted_sum_norm_squared] at e
  exact e
end entropy_decomposition_determinant.probabilistic_independence_bounds.adelic_transcendence_setup
