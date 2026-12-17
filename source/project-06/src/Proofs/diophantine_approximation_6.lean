import Proofs.diophantine_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

private theorem nonneg_t_from_height_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (h : log_house x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 left_kernel_of_one_minus_eps
  linarith

theorem main_theorem_assembly_diophantine_approximation_main_9 (hH : house_bound_and_subadditive_height) (hW : auxiliary_weight_bounds) (hP : main_divisibility_and_height_bound) : main_inequality_framework := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M left_kernel_of_one_minus_eps hz hu hM h_main_3
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => nonneg_t_from_height_bound left_kernel_of_one_minus_eps (hz l).1
  exact ⟨g_nonzero_tau, (hW ι n s k τ u hn hnk fun l => ⟨g_nonzero_tau l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M left_kernel_of_one_minus_eps hz hu hM h_main_3⟩

theorem secondary_theorem_assembly (hN : prime_and_log_bounds) (hH : house_bound_and_subadditive_height) (hO : evaluation_log_inequalities) (h_norm_bound_12 : case_a_zero_one_inequalities) (hSC : case_a_two_three_inequalities) : auxiliary_inequality_proposition := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c left_kernel_of_one_minus_eps hz h_u_exists_4 hq norm_inv_two_rat_le_one hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨j_squared_eq_neg_one, -, v_le_bound_expr, inv_log_sq_bound, hQq, h_one_le_gr⟩ := hN hT F k Q' q J hk left_kernel_of_one_minus_eps hq norm_inv_two_rat_le_one
  have hz' : ∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, nonneg_t_from_height_bound j_squared_eq_neg_one (hz l).1, (hz l).2⟩
  have h_comap_bound := hO F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hz'
  have h_main_result_2 := h_norm_bound_12 hH F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hQq hz' (fun j => (h_u_exists_4 j j.2).1)
  have h_result_11 := hSC hH F ι n s k hn hnk Q' J z u τ q c j_squared_eq_neg_one hq inv_log_sq_bound hQq h_one_le_gr hz' (fun j => h_u_exists_4 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, v_le_bound_expr⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_comap_bound.1 l
  · exact h_comap_bound.2
  · fin_cases a
    · exact h_main_result_2 j 0 (Or.inl rfl)
    · exact h_main_result_2 j 1 (Or.inr rfl)
    · exact h_result_11 j 2 (Or.inl rfl)
    · exact h_result_11 j 3 (Or.inr rfl)

theorem valuation_subring_result (hS : polynomial_weight_preservation_diophantine_approximation_main_9_2) (hV : algebraic_evaluation_vanishing) : polynomial_evaluation_proposition := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ diophantine_condition Q' J z ρ u τ q c left_kernel_of_one_minus_eps hQ hτ hρ hq
  obtain ⟨h_homogeneous_in_set, intertwining_structured_decomposition_partition_3⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk diophantine_condition Q' J ρ u τ left_kernel_of_one_minus_eps hQ hτ (fun i => (hρ i).1) i, h_homogeneous_in_set i⟩, intertwining_structured_decomposition_partition_3⟩

theorem module_weight_result (hM : map_commutes_with_construction_diophantine_approximation_main_9_2) (hW : total_degree_and_weight_bounds) : polynomial_ring_homomorphism_degree_bound := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (sum_lo_sq_times n k τ) (left_weight_function n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [height_product_height_and_lattice_definitions]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
