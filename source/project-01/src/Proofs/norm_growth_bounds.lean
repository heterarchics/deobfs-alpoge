import Proofs.param_degree_bound_statement
import Proofs.diophantine_witt_vector
import Proofs.p_adic_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting relative_rank_complement)
open number_field_data

private theorem norm_nonneg_number_field_main_result {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ mean_log_abs_norm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem map_totalDegree_le_number_field_main_result {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem growth_implies_main_growth_bound (hT : properties_algebraic_number_theory_minkowski) (h1 : dual_annihilator_axioms) (h_aeval_invariance : rank_ratio_bound) (h1f : monotone_in_data) (h2 : paulson_type_abbreviation)
    (h_sz_bound : sz_bound_and_solution_property_ideal_membership_bounds) (h_assignment_existence : assignment_existence) (h_sub_ne_zero : over_product_case) (eval_sum_result : over_main_bound_statement) (combined_framework_bounds : evaluation_tower_height) (hd_one_one : parameter_growth_conditions)
    (hτ1 : E.diophantine_approximation_main_2.tau_upper_bound_ideal_membership_bounds) (base_result_concludes_main_package : over_statement) (group_action_jet_smoothness : evaluation_log_bound) (hV : height_integer_embedding) (hR : witt_vector_frobenius_scalar) :
    growth_implies := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs left_kernel_of_one_minus_eps pl w g τ γ M hτ intertwining_structured_decomposition_partition_3 omega1_relation h_main_4
  have from_membership : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using from_membership
  obtain ⟨hk, hwf⟩ := h_sz_bound ι κ Unit n s k hι hκ hU hn hnk hs
  have h_size_ge_one : 1 ≤ tower_height k := le_trans from_membership hk.le
  have cq_ne_zero : ((E.scaled_f_bound_defined_via_tower_height B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) left_kernel_of_one_minus_eps
  have h_pos_2 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.scaled_f_bound_defined_via_tower_height B k from Nat.mul_pos (Nat.succ_pos _) h_size_ge_one)) cq_ne_zero
  obtain ⟨x, hA, hG, -⟩ := h_assignment_existence ι Unit s k hι hU from_membership hs (fun j _ => g j) τ γ (fun j _ => mean_log_abs_norm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, div_nonneg (norm_nonneg_number_field_main_result _) h_pos_2.le, by rw [div_le_iff₀ h_pos_2]; linarith [(intertwining_structured_decomposition_partition_3 j hj).2.2.1]⟩,
      (intertwining_structured_decomposition_partition_3 j hj).2.2.2.1, by simpa using (intertwining_structured_decomposition_partition_3 j hj).2.2.2.2⟩)
  have b_le_g_sub_u : B (tower_height k) ≤ E.scaled_f_bound_defined_via_tower_height B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one)
  have j_squared_eq_neg_one : auxiliary_bound_gaussian_theta_transformations (B (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ b_le_g_sub_u) left_kernel_of_one_minus_eps
  have hM' : mean_log_abs_norm M ≤ ((main_structure_instance_transcendence_size_parameter ι κ Unit n s k x).k : ℝ) * J :=
    h_main_4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  obtain ⟨q, hq, h_extra_60, cubic_diophantine_bound_for_helper_fn⟩ := hM F _ J (hwf x) (base_result_concludes_main_package ι κ n s k x) (hτ1 ι κ Unit n s k x from_membership) j_squared_eq_neg_one M omega1_relation hM'
  refine ⟨q, hq, h_extra_60, ?_⟩
  intro y e ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, σ, N, hpq, h_fixes_mem, hkp, transition_bound, h_scaled_bound_6, term_grabup⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (hV group_action_jet_smoothness hd_one_one F ι κ n s k hι hκ hn hnk hs (B (tower_height k)) J pl w g τ γ M q y e ρ x cq_ne_zero hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.1⟩) h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, σ, hpq, h_fixes_mem, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, bounded_integral_power_and_root⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact combined_framework_bounds h1 h_aeval_invariance h1f h2 h_sub_ne_zero eval_sum_result hd_one_one ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => mean_log_abs_norm (truncated_oval_component (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => mean_log_abs_norm (w i) / J)
    (fun c => ⟨(map_totalDegree_le_number_field_main_result σ (ρ c)).trans (hρ c).1.1, bounded_integral_power_and_root c⟩) hkp transition_bound h_scaled_bound_6
    (fun i => by show mean_log_abs_norm (y (pl i)) / J = mean_log_abs_norm (w i) / J; rw [h_representation i i.2]) hG (term_grabup _ hrep) hA

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3
