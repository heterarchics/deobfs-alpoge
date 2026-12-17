import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

section
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_width_le_length {K : growth_data_sorting_network_permutation_bounds d n} (hK : K.parameter_constraints_scaled_element_existence) : K.growth_rate_param + K.S.linear_poly_t ≤ K.L := by
  have h1 := hK.root_in_subfield.2.2.1
  have h2 := hK.scaled_power_inequality_parameter_bounds_inequalities hK.j_positive.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_positive.le (hK.q_pow_pos 60).le
  show _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem L_leq_J {K : growth_data_sorting_network_permutation_bounds d n} (hK : K.parameter_constraints_scaled_element_existence) : K.L ≤ K.J :=
  div_le_self hK.j_positive.le (hK.q_pow_ge_one 13)

theorem step_bound_with_dependent_parameters {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.parameter_constraints_scaled_element_existence) (weber_addition_relation_holds : dependency_structure K dep τ)
    (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (β : partition_block dep) (i : ℕ) (hi : i + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β)) :
    K.separation_data R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) (enumerate_inl_index K dep β (i + 1)) (enumerate_inl_index K dep β i) (coefficient_with_base K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (weber_addition_relation_holds.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≤ K.Q ^ 13 + 1 := (Nat.le_succ i).trans hi1
  refine ⟨R.indexed_family_indep, fun δ => (weber_addition_relation_holds.size δ).2, weber_addition_relation_holds.card.1, ?_, ?_, R.det_power_times_gamma.1, R.det_power_times_gamma.2, ?_, weber_addition_relation_holds.sum.2.1⟩
  · intro h
    have := (weber_addition_relation_holds.successor_map_injective β β (i + 1) i hi1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi h).2
    omega
  · rw [weber_addition_relation_holds.weight_formula β i kernel_preservation_bounded_height_polynomials_and_eigenform_exi, weber_addition_relation_holds.weight_formula β (i + 1) hi1]
    have h1 := sum_width_le_length hK
    have h2 := hK.root_in_subfield.2.1
    push_cast
    linarith
  · have e1 : (fun j => coefficient_with_base K dep τ (enumerate_inl_index K dep β (i + 1), j)) = indicator_nonneg_real (G.partition_block.snd_2 β) (i + 1) :=
      funext fun j => weber_addition_relation_holds.coeff_weight_eq β (i + 1) j hi
    have e0 : (fun j => coefficient_with_base K dep τ (enumerate_inl_index K dep β i, j)) = indicator_nonneg_real (G.partition_block.snd_2 β) i :=
      funext fun j => weber_addition_relation_holds.coeff_weight_eq β i j (Nat.le_of_succ_le hi)
    rw [e1, e0]
    exact weber_addition_relation_holds.false_true_indicator_interleave β i
end

theorem implication_e_public : implication_e := by
  intro trivial_opaque_structure_instance filtration_from_base key_implies_structure_holds prop_implies_approx_bound A d n ι _ _ K dep τ hK hS R triangle_inequality_preserved_by_linear_functional M h_extra_49 hM hMb
  obtain ⟨-, -, -, -, -, -, -, smooth_number_monotone_smooth_number_sieve_bounds, smooth_number_additive_smooth_number_sieve_bounds, smooth_number_scalar_smooth_number_sieve_bounds, smooth_number_nonempty_smooth_number_sieve_bounds, smooth_number_zero_smooth_number_sieve_bounds, -, smooth_number_unit_coprime_proof, -⟩ := trivial_opaque_structure_instance.construct_triple_from_structure
  obtain ⟨-, -, -, transfer, -⟩ := trivial_opaque_structure_instance.rep
  have hN := hK.num
  have weber_addition_relation_holds := filtration_from_base K dep τ hN hS
  have convolution_shift_identity_witt_vector_measure := key_implies_structure_holds K hN
  have hμ := hN.mu_one_nonneg_parameter_bounds_inequalities
  have matrix_reduction := smooth_number_scalar_smooth_number_sieve_bounds K.S (Finset.univ : Finset (index_pair_type_sieve_bilinear_intersection_axioms K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep x.1 x.2) + K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → inductive_step_bounded_approximation_arrays (A := A) (q := P) R.Z ((A.pl P).scale_selection ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1))
          (v (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (enumerate_inl_index K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1)
      · exact smooth_number_monotone_smooth_number_sieve_bounds K.S _ _ _ _ (prop_implies_approx_bound K hK R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) _ _ (coefficient_with_base K dep τ) R.yp
          (step_bound_with_dependent_parameters hN weber_addition_relation_holds R x.1 x.2 hx)) le_rfl fun P _ h _ => h
      · exact smooth_number_monotone_smooth_number_sieve_bounds K.S 0 _ _ _ (smooth_number_zero_smooth_number_sieve_bounds K.S _ fun P _ h => absurd h hx) hμ fun P _ h => h
  have hy₀ : K.S.main_arithmetic_geometry_results (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    refine convolution_shift_identity_witt_vector_measure.low _ _ (convolution_shift_identity_witt_vector_measure.smul (K.Q ^ 24) 1 R.y₀ R.lie_algebra_data_3.1) ?_
    rw [mul_one]
    exact Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num)
  have h_zero_locus_line := smooth_number_scalar_smooth_number_sieve_bounds K.S triangle_inequality_preserved_by_linear_functional.toFinset K.S.sieve_constant
    (fun ω P => A.mod_index P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => smooth_number_monotone_smooth_number_sieve_bounds K.S _ _ _ _
      (transfer K.S _ _ hy₀ (convolution_shift_identity_witt_vector_measure.low 1 _ (R.lie_algebra_data_field ω).1 (hN.q_pow_ge_one_nat 60))) le_rfl fun P _ h => h.1
  have h_smooth_coprime := smooth_number_unit_coprime_proof K.S M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMb)
  have evaluate_at_infty := smooth_number_additive_smooth_number_sieve_bounds K.S _ _ _ _ (smooth_number_additive_smooth_number_sieve_bounds K.S _ _ _ _ matrix_reduction h_zero_locus_line) h_smooth_coprime
  have hU : ((Finset.univ : Finset (index_pair_type_sieve_bilinear_intersection_axioms K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast weber_addition_relation_holds.card.2.1
  have q_leq_pow : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.q_pow_monotone (show 1 ≤ 15 by norm_num)
  have hC : (triangle_inequality_preserved_by_linear_functional.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le triangle_inequality_preserved_by_linear_functional).trans h_extra_49) q_leq_pow
  have h_common_denom : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hN.q_pow_monotone (show 1 ≤ 20 by norm_num)
  have qj_le_mu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right h_common_denom hN.j_positive.le).trans hN.Q_pow20_J_le_mu
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.q_at_least_100]) hμ
  have mul_u_le_mul_mu := mul_le_mul_of_nonneg_right hU hμ
  have h_span_ideal := mul_le_mul hC hN.sieve_constant.2.1 hN.sieve_constant.1 (hN.q_pow_pos 15).le
  have lam_ge_hundred := mul_le_mul_of_nonneg_right (hN.hundred_q_pow_i_le_q_pow_j (show 15 < 60 by norm_num)) hμ
  have q_pow_mu_nonneg : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.q_pow_pos 15).le hμ
  obtain ⟨q, hq, ⟨q_in_set, h_smooth_bound⟩, q_in_span_2, -⟩ := smooth_number_nonempty_smooth_number_sieve_bounds K.S _ _ evaluate_at_infty (hN.x_lt_card (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.S.linear_poly_t := (K.S.hP q hq).2
  have h_log_pos_5 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have z_not_in_lattice := sum_width_le_length hN
  have h_root_in_subfield := hN.root_in_subfield.2.1
  have hzJ := hN.root_in_subfield.2.2.1
  have length_le_diam := L_leq_J hN
  have hpos : 0 ≤ (K.L - K.growth_rate_param) / Real.log (q : ℕ) := div_nonneg (by linarith) h_log_pos_5.le
  have hhi : (⌊(K.L - K.growth_rate_param) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) ≤ K.L - K.growth_rate_param :=
    (le_div_iff₀ h_log_pos_5).1 (Nat.floor_le hpos)
  have hlo : K.L - K.growth_rate_param < ((⌊(K.L - K.growth_rate_param) / Real.log (q : ℕ)⌋₊ : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_log_pos_5).1 (Nat.lt_floor_add_one _)
  have floor_log_pos : 0 < ⌊(K.L - K.growth_rate_param) / Real.log (q : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_log_pos_5).2 (by linarith))
  refine ⟨q, ⌊(K.L - K.growth_rate_param) / Real.log (q : ℕ)⌋₊, ⟨hq, floor_log_pos, by linarith, hhi, fun β i hi => ?_⟩, q_in_span_2,
    fun ω hω => h_smooth_bound ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (weber_addition_relation_holds.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1)
  have sieve_nonzero_cond : (⌊(K.L - K.growth_rate_param) / Real.log (q : ℕ)⌋₊ : ℝ) * Real.log (q : ℕ) + weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β i) + K.growth_rate_param ≤
      weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β (i + 1)) := by
    rw [weber_addition_relation_holds.weight_formula β i hi1.le, weber_addition_relation_holds.weight_formula β (i + 1) hi1]
    push_cast
    linarith
  exact q_in_set ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ sieve_nonzero_cond (by linarith [hN.root_in_subfield.1])

end bounded_height_framework.E.ultrafilter_data
