import Proofs.diophantine_complexity_bounds

namespace bounded_height_framework_2.adelic_transcendence_setup

theorem unconditional_main_hypothesis_bundle : main_hypothesis_bundle_implication_diophantine_complexity_bounds := by
  intro lemma_nat_inequality par cert h_val_div_imp B hB j hj
  obtain ⟨distance_p1X_2L, hunit, hsize, h_key⟩ := par j hj
  have not_indep_x : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (mem_and_inv_mem_implies_reduction_nonzero j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ mem_and_inv_mem_implies_reduction_nonzero j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have h_analytic_at_11 : auxiliary_data_structure_matrix_quadratic_forms (scaled_j j) (depth j) (composite_bound_a j) (composite_bound_b j)
      (weighted_degree_support.bound_r_m_N 2 (depth j) (composite_bound_b j)) :=
    cert _ _ _ (5 * mem_and_inv_mem_implies_reduction_nonzero j) _ _ hT not_indep_x (by omega) (by unfold composite_bound_b; omega)
      (lemma_nat_inequality (linear_index j) (mem_and_inv_mem_implies_reduction_nonzero j) hunit)
  have h_nondeg_jacobian_lift := hB (variable_type_a (scaled_j j)) (Fin 3) (surjective_valuation_structure (scaled_j j)) (depth j + 1) 2
    (3 * scaled_j j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) h_key (by omega)
  refine h_val_div_imp j (scaled_j j) (depth j) (composite_bound_a j) (composite_bound_b j) _ (size j) _ (by omega)
    (by unfold scaled_j; omega) not_indep_x (by unfold composite_bound_b; omega) distance_p1X_2L le_rfl
    (by unfold eval_with_offset; omega) h_analytic_at_11 ?_
  exact extended_hypotheses_spectral_sl2_analytic_3.mono h_nondeg_jacobian_lift (by unfold eval_with_offset; omega) (by unfold eval_with_offset; omega)

end bounded_height_framework_2.adelic_transcendence_setup
