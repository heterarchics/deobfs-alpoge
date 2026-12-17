import Proofs.p_adic_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant MvPolynomial hilbert_nullstellensatz_core

theorem main_composite_property_transfer (h1 : spectrum_map_composition) (h_aeval_invariance : dimension_ratio_bound) (h1f : congruence_monotonicity_bound) (h2 : galois_ring_of_integers) (h_sz_bound : sz_bound_and_solution_property_ideal_membership_bounds) (h_assignment_existence : assignment_existence) (h_49 : polynomial_evaluation_bound_hilbert_nullstellensatz_core) (h_sub_ne_zero : product_ideal_membership_ideal_membership_bounds)
    (eval_sum_result_2 : weight_bound_via_dp) (combined_framework_bounds : combined_framework_conclusion_ideal_membership_bounds) (hd_one_one : parameter_growth_conditions) (hT : tau_upper_bound_ideal_membership_bounds) (hV : main_approximation_implication_ideal_membership_bounds) (hR : p_adic_approximation_property_witt_vector_weight_filtration) : property_transfer_via_composition_approximation_framework := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M left_kernel_of_one_minus_eps hτ intertwining_structured_decomposition_partition_3 hM h_main_3
  have from_membership : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := h_sz_bound ι κ φ n s k hι hκ hφ hn hnk hs
  have h_size_ge_one : 1 ≤ tower_height k := le_trans from_membership hk.le
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_size_ge_one) left_kernel_of_one_minus_eps
  obtain ⟨x, hA, hG, -⟩ := h_assignment_existence ι φ s k hι hφ from_membership hs g τ γ (fun j f => negation_vector (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((intertwining_structured_decomposition_partition_3 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_2.le, by
      rw [div_le_iff₀ h_pos_2]; linarith [((intertwining_structured_decomposition_partition_3 j hj).1 f).2.2.2]⟩, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2⟩)
  have hM' : negation_vector M ≤ ((main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℝ) * J :=
    h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  have j_squared_eq_neg_one : ((F (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    exact_mod_cast (show F (tower_height k) ≤ scaled_f_bound_defined_via_tower_height F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one))
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF _ (hwf x) (hT ι κ φ n s k x from_membership) J j_squared_eq_neg_one M hM hM'
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, ?_⟩
  intro y e ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, N, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, term_qfjbfg⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (hV h_49 hd_one_one ι κ φ n s k hι hκ hφ hn hnk hs (F (tower_height k)) J pl w g τ γ M q y e ρ x left_kernel_of_one_minus_eps hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1⟩) q_in_span_2 h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, prime_factor_data, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => prime_factor_data (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, gauss_valuation_on_polynomials⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_representation hz
  exact combined_framework_bounds h1 h_aeval_invariance h1f h2 h_sub_ne_zero eval_sum_result_2 hd_one_one ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (evaluate_y_over_D (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => negation_vector (eval_integer_coefficient (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => negation_vector (w i f) / J)
    (fun c => ⟨(hρ c).1.1, gauss_valuation_on_polynomials c⟩) (fun j _ f => by rw [totalDegree_X]; exact from_membership) hkp transition_bound h_scaled_bound_6
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (term_qfjbfg _ hrep) hA

end bounded_height_framework.E.diophantine_approximation_main_4
