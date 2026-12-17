import Proofs.weighted_degree_support_4
import Proofs.witt_vector_eval_truncation
import Proofs.witt_vector_norm_bound
import Proofs.witt_vector_eval
import Proofs.major_arc_vanishing

namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3

theorem main_result_instantiation : paulson_type_abbreviation := major_arc_vanishing_criterion witt_truncation_evaluation.evaluation_commutes_with_truncation_main witt_truncation_evaluation.norm_bound_preservation_under_truncated_evaluation witt_truncation_evaluation.valuation_bound_preserved_under_truncated_evaluation
  fun d n M p _ hp => hilbert_nullstellensatz_core.schwarz_lemma_p_adic_hilbert_nullstellensatz_core_3 d n M p hp _

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions in
theorem bound_as_min_of_two : parameterized_paulson_type fun d n M => min (weighted_degree_support.bound_d_n_M d n M) (hilbert_nullstellensatz_core.scaled_recursive_bound d n M) := by
  refine major_arc_vanishing_criterion witt_truncation_evaluation.evaluation_commutes_with_truncation_main witt_truncation_evaluation.norm_bound_preservation_under_truncated_evaluation witt_truncation_evaluation.valuation_bound_preserved_under_truncated_evaluation fun d n M p _ => ?_
  rcases le_total (weighted_degree_support.bound_d_n_M d n M) (hilbert_nullstellensatz_core.scaled_recursive_bound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => weighted_degree_support.property_for_all_d d n M p hp _ θ Q hθ
      (mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => hilbert_nullstellensatz_core.schwarz_lemma_p_adic_hilbert_nullstellensatz_core_3 d n M p hp _

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
