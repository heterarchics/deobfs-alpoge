import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (indicator_nonneg_real)
open bounded_height_framework_2.G (partition_block dimension_parameters)

namespace existence_of_good_prime

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_width_le_length {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) : K.growth_rate_param + K.S.linear_poly_t ≤ K.L := by
  have h1 := hK.root_in_subfield.2.2.1
  have h2 := hK.scaled_power_inequality_parameter_bounds_inequalities hK.j_positive.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_positive.le (hK.q_pow_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem twice_degree_bound_by_L {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) : 2 * K.growth_rate_param ≤ K.L := by
  have h1 := hK.root_in_subfield.2.2.1
  have h2 := hK.scaled_power_inequality_parameter_bounds_inequalities hK.j_positive.le (show 13 < 60 by norm_num)
  have h3 := hK.root_in_subfield.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_positive.le (hK.q_pow_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem L_leq_J {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) : K.L ≤ K.J :=
  div_le_self hK.j_positive.le (hK.q_pow_ge_one 13)

theorem scaling_preserves_property_S {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_constraints_scaled_element_existence) (term_mul : good_kernel_structure_sieve_bilinear_intersection_axioms K) {c : ℕ} (y : A.M.F)
    (hy : K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.main_arithmetic_geometry_results (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine term_mul.low _ _ (term_mul.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.q_lower_bound; omega) (by omega)

theorem main_approximation_bound_degree_approximation_bounds (prop_implies_approx_bound : separation_implies_approximation_existence) {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.parameter_constraints_scaled_element_existence) (term_mul : sieve_structure_sieve_bilinear_intersection_axioms K.S) (range_x_subset_elim_x_y : dependency_structure K dep τ) (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) :
    K.S.almost_every_def K.μ fun P => (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep x.1 x.2) + K.growth_rate_param ≤
        weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      inductive_step_bounded_approximation_arrays (X := A.X P.1) R.Z ((A.prime_subgroup P.1).nonunit_iff_has_zero ((m : ℝ≥0) • R.yp))
        (reindex_valuation (elementary_row_update (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1)) (enumerate_inl_index K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (range_x_subset_elim_x_y.ideal_span_implies_ker_membership (G.partition_block.fst_2 x.1)).2.1
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have kernel_nonzero : enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1) ≠ enumerate_inl_index K dep x.1 x.2 := by
      intro h
      have := (range_x_subset_elim_x_y.successor_map_injective _ _ _ _ hi1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi h).2
      omega
    have h_index_eq : has_int_sieve_bilinear_intersection_axioms_2.int (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1)) = has_int_sieve_bilinear_intersection_axioms_2.int (enumerate_inl_index K dep x.1 x.2) :=
      (range_x_subset_elim_x_y.kind.1 _ _).trans (range_x_subset_elim_x_y.kind.1 _ _).symm
    have sieve_nonzero_cond : weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep x.1 x.2) + 2 * K.growth_rate_param ≤
        weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [range_x_subset_elim_x_y.weight_formula _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi, range_x_subset_elim_x_y.weight_formula _ _ hi1]
      have := twice_degree_bound_by_L hK
      push_cast
      linarith
    have e1 : (fun j => coefficient_with_base K dep τ (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1), j)) =
        indicator_nonneg_real (G.partition_block.snd_2 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => range_x_subset_elim_x_y.coeff_weight_eq _ _ j hx
    have e0 : (fun j => coefficient_with_base K dep τ (enumerate_inl_index K dep x.1 x.2, j)) = indicator_nonneg_real (G.partition_block.snd_2 x.1) x.2 :=
      funext fun j => range_x_subset_elim_x_y.coeff_weight_eq _ _ j (Nat.le_of_succ_le hx)
    have hint : interleave_condition (fun j => coefficient_with_base K dep τ (enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => coefficient_with_base K dep τ (enumerate_inl_index K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact range_x_subset_elim_x_y.false_true_indicator_interleave x.1 x.2
    exact term_mul.mono (prop_implies_approx_bound K hK R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) _ _ (coefficient_with_base K dep τ) R.yp R.indexed_family_indep
      (fun δ => (range_x_subset_elim_x_y.size δ).2) range_x_subset_elim_x_y.card.1 kernel_nonzero h_index_eq sieve_nonzero_cond R.det_power_times_gamma.1 R.det_power_times_gamma.2 hint) le_rfl
      fun P _ h _ => h
  · exact term_mul.mono (term_mul.of_forall (q := fun _ => True) fun _ _ => trivial) hK.mu_one_nonneg_parameter_bounds_inequalities
      fun _ _ _ h => absurd h hx

end existence_of_good_prime

open existence_of_good_prime in
theorem implication_e_public : implication_e := by
  intro embedding_bounds_implies_sieve_2 transfer filtration_from_base key_implies_structure_holds prop_implies_approx_bound A n ι _ _ K dep τ hN hS R triangle_inequality_preserved_by_linear_functional M h_extra_81 hM hMb
  have term_mul := embedding_bounds_implies_sieve_2 K.S
  have range_x_subset_elim_x_y := filtration_from_base K dep τ hN hS
  have mk := key_implies_structure_holds K hN
  have hμ := hN.mu_one_nonneg_parameter_bounds_inequalities
  have h_last_bound_2 := hN.sieve_constant.1
  have twelve_sum_le_mu := hN.twelve_times_sum_over_eta_le_mu
  have matrix_reduction_2 := term_mul.all (Finset.univ : Finset (index_pair_type_sieve_bilinear_intersection_axioms K dep)) K.μ _
    fun x _ => main_approximation_bound_degree_approximation_bounds prop_implies_approx_bound hN term_mul range_x_subset_elim_x_y R x
  have h_convolution_all := term_mul.all (Finset.range K.j₀) (K.S.sieve_constant + K.S.sieve_constant)
    (fun l P => A.B.mod_index P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.mod_index P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.power_two_le_n.2.2 l (Finset.mem_range.1 hl).le).1
      have h_mv_result := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.q_lower_bound; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have pow_le_pow_result := mk.low _ _ h_mv_result (Nat.pow_le_pow_right hQ (by norm_num))
      exact term_mul.and
        (term_mul.mono (transfer K.S _ _ (scaling_preserves_property_S hN mk _ hU le_rfl) pow_le_pow_result).2.2 le_rfl
          fun _ _ h => h.1)
        (term_mul.mono (transfer K.S _ _ (scaling_preserves_property_S hN mk _ h_mv_result le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.main_arithmetic_geometry_results (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.power_two_le_n.2.2 0 (Nat.zero_le _)).1
    rw [R.power_two_le_n.1] at h0
    exact scaling_preserves_property_S hN mk _ h0 (by norm_num)
  have h_zero_locus_line := term_mul.all triangle_inequality_preserved_by_linear_functional.toFinset K.S.sieve_constant
    (fun ω P => A.B.mod_index P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => term_mul.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.lie_algebra_bound ω).1 (hN.q_pow_ge_one_nat 200))).2.2 le_rfl fun _ _ h => h.1
  have h_smooth_coprime := term_mul.depth M (K.Q * K.J) hM hMb
  have evaluate_at_infty := term_mul.and (term_mul.and (term_mul.and matrix_reduction_2 h_convolution_all) h_zero_locus_line) h_smooth_coprime
  have q_leq_pow := hN.q_pow_pos 15
  have hU : ((Finset.univ : Finset (index_pair_type_sieve_bilinear_intersection_axioms K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast range_x_subset_elim_x_y.card.2.1
  have h_q_plus_one_bound : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.q_pow_monotone (show 1 ≤ 15 by norm_num)
  have card_lower_bound_3 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.q_pow_pos 2]) (hN.hundred_q_pow_i_le_q_pow_j (show 2 < 15 by norm_num))
  have hC : (triangle_inequality_preserved_by_linear_functional.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le triangle_inequality_preserved_by_linear_functional).trans h_extra_81) h_q_plus_one_bound
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have qj_le_mu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.q_pow_monotone (show 1 ≤ 20 by norm_num))
      hN.j_positive.le).trans hN.Q_pow20_J_le_mu
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC twelve_sum_le_mu h_last_bound_2 q_leq_pow.le
  have bound_on_bind_one_pow_height_bound_parameters : ((Finset.range K.j₀).card : ℝ) * (K.S.sieve_constant + K.S.sieve_constant) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.sieve_constant + K.S.sieve_constant)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.q_pow_pos 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right card_lower_bound_3 hμ
  have symplectic_action_implies_matrix_en : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.q_at_least_100]) h_q_plus_one_bound) hμ
  have lam_ge_hundred := mul_le_mul_of_nonneg_right (hN.hundred_q_pow_i_le_q_pow_j (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, p_eq_maximal_ideal⟩, hPc⟩, h_divides_2⟩ := term_mul.sieve_bilinear_field evaluate_at_infty (hN.x_lt_card (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.linear_poly_t := (K.S.hP P hP).2
  have h_log_pos_5 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have z_not_in_lattice := sum_width_le_length hN
  have length_le_diam := L_leq_J hN
  have hzJ := hN.root_in_subfield.2.2.1
  have hzs := hN.root_in_subfield.1
  have hpos : 0 ≤ (K.L - K.growth_rate_param) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) h_log_pos_5.le
  have hhi : (⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.growth_rate_param :=
    (le_div_iff₀ h_log_pos_5).1 (Nat.floor_le hpos)
  have hlo : K.L - K.growth_rate_param <
      ((⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ h_log_pos_5).1 (Nat.lt_floor_add_one _)
  have floor_log_pos : 0 < ⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_log_pos_5).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.shift_join P hP).2, floor_log_pos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => p_eq_maximal_ideal l (Finset.mem_range.2 hl)⟩, h_divides_2,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (range_x_subset_elim_x_y.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1)
  have sieve_nonzero_cond : (⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β i) + K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β (i + 1)) := by
    rw [range_x_subset_elim_x_y.weight_formula β i hi1.le, range_x_subset_elim_x_y.weight_formula β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ sieve_nonzero_cond (by linarith)

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
