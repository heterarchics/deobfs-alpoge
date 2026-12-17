module

public import Proofs.extremal_evaluation_infinity
import Proofs.slope_distance_bounds
import Proofs.mobius_one_point_embedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {X P L : full_equivalence_data a}
private abbrev threshold_Y_S (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (onepoint_embedding_zmodp_to_k p)
private abbrev approximation_step_frobenius_approximation_convergence (X : full_equivalence_data a) (v : OnePoint K) : M.F := X.half_sum_def (Function.invFun (onepoint_embedding_zmodp_to_k p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem mem_projective_line_finite_set (s : OnePoint (ZMod p)) : onepoint_embedding_zmodp_to_k p s ∈ threshold_Y_S K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem projective_line_card_minus_two : ((threshold_Y_S K p).card : ℝ) = p + 1 := by
  simp only [threshold_Y_S, projective_line_cardinality_probabilistic_independence_bounds, Nat.cast_add, Nat.cast_one]
private theorem degree_constant_on_finite_set (X : full_equivalence_data a) :
    ∀ v ∈ threshold_Y_S K p, norm_from_origin (approximation_step_frobenius_approximation_convergence X v) = norm_from_origin (X.half_sum_def OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [approximation_step_frobenius_approximation_convergence, inv_fun_left_id_one_point]; exact full_equivalence_data.norm_independent_of_point_bounded_linear_combination_extremality X s _
private theorem intersection_number_half_degree (h : all_four_evals_vanish L X) :
    ∀ v ∈ threshold_Y_S K p, inner_product_form (approximation_step_frobenius_approximation_convergence L v) (approximation_step_frobenius_approximation_convergence X v) = f_zero_distance L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [approximation_step_frobenius_approximation_convergence, inv_fun_left_id_one_point]; exact h.inner_product_half_of s
end
private theorem degree_via_evaluation_sum (X : full_equivalence_data a) : X.S = norm_from_origin (complex_place_gaussian_factor p (threshold_Y_S K p) (approximation_step_frobenius_approximation_convergence X)) := by
  rw [full_equivalence_data.S_formula, degree_equals_weighted_sum_of_norms]
private theorem extremal_existence (h : L.is_extremal_condition) :
    ∃ w : linear_recurrence_and_polynomial_bounds p M, extremal_vector_structure (threshold_Y_S K p) (approximation_step_frobenius_approximation_convergence L) (norm_from_origin (L.half_sum_def OnePoint.infty)) w := by
  refine pairwise_separated_equal_norm.extremal_existence ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, degree_constant_on_finite_set L⟩
    (by simp only [threshold_Y_S, projective_line_cardinality_probabilistic_independence_bounds]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [approximation_step_frobenius_approximation_convergence, inv_fun_left_id_one_point]
    exact L.distinct_index_orthogonality (ne_of_apply_ne _ hst)
  · rw [projective_line_card_minus_two, ← degree_via_evaluation_sum, (S_characterization_via_infty L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.top_val = 1)
include hM
private theorem existence_of_distance_and_phi_combined_element_construction_3 (h : good_pair_structure_bounded_linear_combination_extremality X P) : ∃ (d : ℝ) (φ : linear_recurrence_and_polynomial_bounds p M),
    equal_distance_configuration (threshold_Y_S K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • approximation_step_frobenius_approximation_convergence P v) (approximation_step_frobenius_approximation_convergence X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.half_sum_def OnePoint.infty =
      (2 : ℝ≥0) • P.half_sum_def OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, equal_distance_existence (Finset.card_pos.2 ⟨_, mem_projective_line_finite_set OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.half_sum_def OnePoint.infty) (X.half_sum_def OnePoint.infty)) ?_⟩
  · simp only [approximation_step_frobenius_approximation_convergence, ← smul_measure_commute]
    exact (degree_via_evaluation_sum _).symm.trans (h.lift_to_non_T_sigma.size_of_scaled_special_is_zero hM)
  · simp only [approximation_step_frobenius_approximation_convergence, inv_fun_left_id_one_point, ← smul_measure_commute]
    exact full_equivalence_data.distance_independent_of_point _ _ _ _
  · rw [← degree_via_evaluation_sum, h.eq, distance_p1X_2L, ← e, normed_smul_metric_space.dist_smul_nnreal, projective_line_card_minus_two, dist_comm]
    push_cast
    ring
theorem height_bound_via_pair_difference (h : good_pair_structure_bounded_linear_combination_extremality X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -inner_product_form (X.half_sum_def u) (P.half_sum_def s ⊞₂ X.half_sum_def t) ≤ (f_zero_distance P X - f_zero_distance X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := existence_of_distance_and_phi_combined_element_construction_3 hM h
  obtain ⟨w, hw⟩ := extremal_existence h.lift_to_non_T_sigma
  have key := hφ.zmod_shift_division hw (degree_constant_on_finite_set P)
    (fun v boolean_component_weight => by rw [degree_constant_on_finite_set X v boolean_component_weight]) (intersection_number_half_degree h.compat.symm)
    (by rw [projective_line_card_minus_two]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (mem_projective_line_finite_set s) (mem_projective_line_finite_set t) (mem_projective_line_finite_set u) ((onepoint_embedding_zmodp_to_k p).injective.ne hst)
  simp only [approximation_step_frobenius_approximation_convergence, inv_fun_left_id_one_point] at key
  linarith [full_equivalence_data.norm_squared_half_of_f_zero X OnePoint.infty, norm_sq_eq_sq_norm (X.f 0)]
theorem height_bound_scaled_curve_pair (h : good_pair_structure_bounded_linear_combination_extremality X ((p : ℝ≥0) • L)) (hc : all_four_evals_vanish L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -inner_product_form (L.half_sum_def u) (X.half_sum_def s ⊞₂ L.half_sum_def t) ≤ (f_zero_distance X L - f_zero_distance L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := existence_of_distance_and_phi_combined_element_construction_3 hM h
  obtain ⟨w, hw⟩ := extremal_existence ((special_iff_smul hM).1 h.lift_to_non_T_sigma)
  simp only [approximation_step_frobenius_approximation_convergence, smul_measure_commute, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.restrict_parameters_to_smaller_exponent hw (degree_constant_on_finite_set L) (fun v boolean_component_weight => by rw [degree_constant_on_finite_set X v boolean_component_weight]) (intersection_number_half_degree hc)
    (by rw [projective_line_card_minus_two]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (mem_projective_line_finite_set s) (mem_projective_line_finite_set t) (mem_projective_line_finite_set u) ((onepoint_embedding_zmodp_to_k p).injective.ne hst)
  simp only [approximation_step_frobenius_approximation_convergence, inv_fun_left_id_one_point] at key
  linarith [full_equivalence_data.norm_squared_half_of_f_zero L OnePoint.infty, norm_sq_eq_sq_norm (L.f 0), inner_symm_normed_cone_structure (X.f 0) (L.f 0)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.combined_element_construction
