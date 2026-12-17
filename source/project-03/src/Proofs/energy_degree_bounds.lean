import Proofs.conjugate_approximation

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem predicate_monotonicity_exponential_and_computability_lemmas {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : computable_dichotomy P) : computable_dichotomy P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem energy_zero_cases {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : max_polynomial_degree β Q = 0) : eventually_nonneg_dominant β Q ∨ some_negative_dominant β Q := by
  by_cases hL : ∃ m, leading_coeff_dominant_sum β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have total_coeff_degree : ∀ i ∈ dominant_roots_indices β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ max_polynomial_degree β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have valuation_bound_estimate_discriminant_solution_decomposition : dominant_term_real_part β Q x m = leading_coeff_dominant_sum β Q m := by
      unfold dominant_term_real_part leading_coeff_dominant_sum
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, total_coeff_degree i hi]
      simp
    rw [valuation_bound_estimate_discriminant_solution_decomposition]
    exact hL m

theorem main_conclusion_binet_and_degree_bounds (h_ae_linear : nonvanishing_determinant_condition) (h_l1_norm_height : complex_approximation_with_conjugate_symmetry)
    (exp_comp_lemmas : main_implication_chain_proposition_exponential_and_computability_lemmas) (hRoot : existence_of_max_degree_index) (h_intro_32 : existence_of_nontrivial_max_degree_index)
    (h_degree_exclusion : second_implication_chain_degree_exclusion) (computable_bound_2 : exists_computable_positive_bound)
    (h_intro_vars_4 : exists_computable_eventual_nonnegativity_bound) (neg_witness_pair : exists_computable_pair_bounded_negativity_witness) (computable_bound_fn : exists_computable_bound_function)
    (h_main_6 : main_implication_computable_dichotomy) (h_irreducible_decomp : property_decomposition)
    (sup_height_over_rows : list_to_sequence_property) :
    existence_of_binet_representation ∧ degree_sum_bound_exponential_and_computability_lemmas ∧ exists_computable_positive_bound ∧ computable_sign_or_combined ∧
      computable_zero_rank_tests ∧ computable_property_tests ∧ computable_tests_bounded_length := by
  have h_approx_degree_bound : complex_approximation_degree_and_conjugate_bound := exp_comp_lemmas h_ae_linear h_l1_norm_height
  have h_param_6 : degree_exclusion := h_degree_exclusion h_approx_degree_bound hRoot h_intro_32
  have hT : computable_dichotomy fun _ β Q => good_case β Q := h_main_6 h_param_6 h_intro_vars_4 neg_witness_pair computable_bound_fn
  have sl_condition : computable_dichotomy fun _ β Q => eventually_nonneg_dominant β Q ∨ some_negative_dominant β Q :=
    predicate_monotonicity_exponential_and_computability_lemmas (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have h_weighted_bound_3 : computable_dichotomy fun _ β Q => max_polynomial_degree β Q = 0 :=
    predicate_monotonicity_exponential_and_computability_lemmas (fun _ _ _ h => energy_zero_cases h) sl_condition
  refine ⟨?_, ?_, computable_bound_2, ⟨sl_condition, h_irreducible_decomp _ sl_condition⟩, h_irreducible_decomp _ h_weighted_bound_3, ⟨hT, h_irreducible_decomp _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := h_l1_norm_height k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (h_approx_degree_bound k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (h_irreducible_decomp _ hT).1
    obtain ⟨g, hg, alg_elem_in_bot_over_alg_closed⟩ := (h_irreducible_decomp _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : property_holds_for_all_representations (fun _ β Q => good_case β Q) a.length (iterate_head_value a init) := by
      intro r hr s β Q group_convolution_form _
      right; right; left
      have hc := (h_approx_degree_bound _ _ _ _ (sup_height_over_rows a init hl) r hr s β Q group_convolution_form).1
      have hsub : total_degree_plus_one β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold total_degree_plus_one dominant_roots_indices
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, alg_elem_in_bot_over_alg_closed a init hl nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
