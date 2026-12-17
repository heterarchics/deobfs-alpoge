module

public import Proofs.probabilistic_independence_2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem map_invfun_preserves_predicate {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (proportional_entries_from (K := positive_valuation_set p) p), P (Function.invFun (proportional_entries_from p) w) := by
  simpa [inv_fun_left_id_one_point] using h

theorem sum_map_congruence (h : ∀ v ∈ C, z v = z' v) (s) : fibonacci_map_zmod_p p C z s = fibonacci_map_zmod_p p C z' s :=
  sum_congr_probabilistic_independence_bounds p _ _ _ _ (map_invfun_preserves_predicate h)

theorem sum_le_max_inner_product (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, fin_sum_inclusion (z v) u ≤ fin_sum_inclusion (fibonacci_map_zmod_p p C z s) u := by
  simpa [fibonacci_map_zmod_p, inv_fun_left_id_one_point] using sum_seminorm_le_seminorm_sum p (C.map (proportional_entries_from (K := positive_valuation_set p) p))
    (fun w => z (Function.invFun (proportional_entries_from p) w)) (proportional_entries_from p s) u

theorem weighted_sum_empty (z : OnePoint (ZMod p) → M.F) (s) : fibonacci_map_zmod_p p ∅ z s = 0 :=
  (sum_congr_probabilistic_independence_bounds p _ _ (fun _ => 0) _ (by simp)).trans (P_at_zero_equals_zero p _ _)

theorem weighted_sum_singleton {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    fibonacci_map_zmod_p p C z s = z a := by
  rw [fibonacci_map_zmod_p, sum_subset_zero_ext p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    sum_singleton_2, inv_fun_left_id_one_point]
  simpa [inv_fun_left_id_one_point] using h0

private theorem lifted_sum_pair_property {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {N : Finset (OnePoint (positive_valuation_set p))}
    {y : OnePoint (positive_valuation_set p) → M.F} (hy : ∀ v ∈ N, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (y v)) (t : OnePoint (positive_valuation_set p)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (limit_of_frobenius_twists p N y t) ∧ fin_sum_inclusion (limit_of_frobenius_twists p N y t) n = ∑ v ∈ N, fin_sum_inclusion (y v) n := by
  have e : ∑ v ∈ N, (fin_sum_inclusion (y v) n + fin_sum_inclusion (y v) n') = 0 :=
    Finset.sum_eq_zero fun v boolean_component_weight => (hn.bilinear_form_tau_equivalence _).1 (hy v boolean_component_weight)
  rw [Finset.sum_add_distrib] at e
  have := antipodal_inner_product_nonpos hn (limit_of_frobenius_twists p N y t)
  have := sum_seminorm_le_seminorm_sum p N y t n
  have := sum_seminorm_le_seminorm_sum p N y t n'
  exact ⟨(hn.bilinear_form_tau_equivalence _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ v ∈ C, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z v))
include hn hk

theorem lifted_sum_preserves_relation (s) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (fibonacci_map_zmod_p p C z s) :=
  (lifted_sum_pair_property hn (map_invfun_preserves_predicate hk) _).1

theorem weighted_sum_add_scalar (c : ℝ≥0) (s) :
    fibonacci_map_zmod_p p C (fun v => z v ⊞₂ c • n) s = fibonacci_map_zmod_p p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := map_invfun_preserves_predicate hk
  set N := C.map (proportional_entries_from (K := positive_valuation_set p) p)
  set y : OnePoint (positive_valuation_set p) → M.F := fun w => z (Function.invFun (proportional_entries_from p) w)
  set η := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      fin_sum_inclusion ((omega_comap p N y).box_sum_over_finite_set t) (η.box_sum_over_finite_set t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, fin_sum_inclusion (y v) n := by
    rw [limit_component_identity, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity, inner_smul_right_normed_cone_structure, (lifted_sum_pair_property hn hy t).2]
  have hlim := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_tendsto (omega_comap p N y) η
  simp only [hip] at hlim
  show limit_of_frobenius_twists p N (fun w => y w ⊞₂ c • n) (proportional_entries_from p s) = limit_of_frobenius_twists p N y (proportional_entries_from p s) ⊞₂ _
  rw [← limit_component_identity, circumcenter_scaled_sum_decomposition p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.map_add_under_bound _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, limit_component_identity, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.principal_projection_identity]

theorem weighted_sum_projection (s) : fin_sum_inclusion n (fibonacci_map_zmod_p p C z s) = ∑ v ∈ C, fin_sum_inclusion n (z v) := by
  simpa [fibonacci_map_zmod_p, inv_fun_left_id_one_point, hermitian_trace_form_symmetric n] using
    (lifted_sum_pair_property hn (map_invfun_preserves_predicate hk) (proportional_entries_from p s)).2

end entropy_decomposition_determinant.probabilistic_independence_bounds
