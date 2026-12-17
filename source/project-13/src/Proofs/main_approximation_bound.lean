import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace degree_approximation_bounds

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem degree_plus_s_bound_by_L {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) : K.growth_rate_param + K.S.linear_poly_t ≤ K.L := by
  have h1 := hK.root_in_subfield.2.2.1
  have h2 := hK.div_pow_Q_antitone hK.j_positive.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_positive.le (hK.q_pow_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem twice_degree_bound_by_L {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) : 2 * K.growth_rate_param ≤ K.L := by
  have h1 := hK.root_in_subfield.2.2.1
  have h2 := hK.div_pow_Q_antitone hK.j_positive.le (show 13 < 60 by norm_num)
  have h3 := hK.root_in_subfield.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.j_positive.le (hK.q_pow_pos 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem L_leq_J {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) : K.L ≤ K.J :=
  div_le_self hK.j_positive.le (hK.q_pow_ge_one 13)

theorem scaling_preserves_property_S {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) (convolution_shift_identity_witt_vector_measure : kernel_properties_structure K) {c : ℕ} (y : A.M.F)
    (hy : K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.main_arithmetic_geometry_results (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine convolution_shift_identity_witt_vector_measure.low _ _ (convolution_shift_identity_witt_vector_measure.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.q_lower_bound; omega) (by omega)

theorem main_approximation_bound_degree_approximation_bounds (prop_implies_approx_bound : prime_power_approximation_existence) {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.parameter_bounds_structure) (convolution_shift_identity_witt_vector_measure : sieve_system_properties K.S) (nat_literal_bound : decomposition_structure_properties K dep τ) (R : construction_data_main_estimates_and_descent K dep τ) (x : index_pair_type_sieve_bilinear_intersection_axioms K dep) :
    K.S.almost_every_def K.μ fun P => (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + S_bound K dep (index_split_def K dep x.1 x.2) + K.growth_rate_param ≤
        S_bound K dep (index_split_def K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      inductive_step_bounded_approximation_arrays (X := A.X P.1) R.Z ((A.prime_subgroup P.1).scale_selection ((m : ℝ≥0) • R.yp))
        (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent (index_split_def K dep x.1 ((x.2 : ℕ) + 1)) (index_split_def K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (nat_literal_bound.ideal_span_implies_ker_membership (G.partition_block.fst_2 x.1)).2.1
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have kernel_nonzero : index_split_def K dep x.1 ((x.2 : ℕ) + 1) ≠ index_split_def K dep x.1 x.2 := by
      intro h
      have := (nat_literal_bound.successor_map_injective _ _ _ _ hi1 kernel_preservation_bounded_height_polynomials_and_eigenform_exi h).2
      omega
    have h_index_eq : has_int_sieve_bilinear_intersection_axioms_3.int (index_split_def K dep x.1 ((x.2 : ℕ) + 1)) = has_int_sieve_bilinear_intersection_axioms_3.int (index_split_def K dep x.1 x.2) :=
      (nat_literal_bound.kind.1 _ _).trans (nat_literal_bound.kind.1 _ _).symm
    have sieve_nonzero_cond : S_bound K dep (index_split_def K dep x.1 x.2) + 2 * K.growth_rate_param ≤
        S_bound K dep (index_split_def K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [nat_literal_bound.weight_formula _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi, nat_literal_bound.weight_formula _ _ hi1]
      have := twice_degree_bound_by_L hK
      push_cast
      linarith
    have e1 : (fun j => coefficient_with_base K dep τ (index_split_def K dep x.1 ((x.2 : ℕ) + 1), j)) =
        indicator_at_offset (G.partition_block.snd_2 x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => nat_literal_bound.coeff_weight_eq _ _ j hx
    have e0 : (fun j => coefficient_with_base K dep τ (index_split_def K dep x.1 x.2, j)) = indicator_at_offset (G.partition_block.snd_2 x.1) x.2 :=
      funext fun j => nat_literal_bound.coeff_weight_eq _ _ j (Nat.le_of_succ_le hx)
    have hint : interleave_condition (fun j => coefficient_with_base K dep τ (index_split_def K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => coefficient_with_base K dep τ (index_split_def K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact nat_literal_bound.complement_indicator_relation x.1 x.2
    exact convolution_shift_identity_witt_vector_measure.mono (prop_implies_approx_bound K hK R.Z (S_bound K dep) _ _ (coefficient_with_base K dep τ) R.yp R.indexed_family_indep
      (fun δ => (nat_literal_bound.size δ).2) nat_literal_bound.card.1 kernel_nonzero h_index_eq sieve_nonzero_cond R.det_power_times_gamma.1 R.det_power_times_gamma.2 hint) le_rfl
      fun P _ h _ => h
  · exact convolution_shift_identity_witt_vector_measure.mono (convolution_shift_identity_witt_vector_measure.of_forall (q := fun _ => True) fun _ _ => trivial) hK.lift_mu_nonneg
      fun _ _ _ h => absurd h hx

end degree_approximation_bounds

open degree_approximation_bounds in
theorem implication_e_holds_main_estimates_and_descent : implication_e := by
  intro embedding_bounds_implies_sieve_2 transfer filtration_from_base key_implies_structure_holds prop_implies_approx_bound A n ι _ _ K dep τ hN hS R triangle_inequality_preserved_by_linear_functional M h_extra_23 hM hMb
  have convolution_shift_identity_witt_vector_measure := embedding_bounds_implies_sieve_2 K.S
  have nat_literal_bound := filtration_from_base K dep τ hN hS
  have mk := key_implies_structure_holds K hN
  have hμ := hN.lift_mu_nonneg
  have h_last_bound := hN.sieve_constant.1
  have twelve_sum_le_mu := hN.s_bound_le_mu
  have matrix_reduction_2 := convolution_shift_identity_witt_vector_measure.all (Finset.univ : Finset (index_pair_type_sieve_bilinear_intersection_axioms K dep)) K.μ _
    fun x _ => main_approximation_bound_degree_approximation_bounds prop_implies_approx_bound hN convolution_shift_identity_witt_vector_measure nat_literal_bound R x
  have h_convolution_all := convolution_shift_identity_witt_vector_measure.all (Finset.range K.j₀) (K.S.sieve_constant + K.S.sieve_constant)
    (fun l P => A.B.Sub_scaled P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.Sub_scaled P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.power_two_le_n.2.2 l (Finset.mem_range.1 hl).le).1
      have h_mv_result := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.q_lower_bound; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have pow_le_pow_result := mk.low _ _ h_mv_result (Nat.pow_le_pow_right hQ (by norm_num))
      exact convolution_shift_identity_witt_vector_measure.and
        (convolution_shift_identity_witt_vector_measure.mono (transfer K.S _ _ (scaling_preserves_property_S hN mk _ hU le_rfl) pow_le_pow_result).2.2 le_rfl
          fun _ _ h => h.1)
        (convolution_shift_identity_witt_vector_measure.mono (transfer K.S _ _ (scaling_preserves_property_S hN mk _ h_mv_result le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.main_arithmetic_geometry_results (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.power_two_le_n.2.2 0 (Nat.zero_le _)).1
    rw [R.power_two_le_n.1] at h0
    exact scaling_preserves_property_S hN mk _ h0 (by norm_num)
  have h_zero_locus_line := convolution_shift_identity_witt_vector_measure.all triangle_inequality_preserved_by_linear_functional.toFinset K.S.sieve_constant
    (fun ω P => A.B.Sub_scaled P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => convolution_shift_identity_witt_vector_measure.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.lie_algebra_bound ω).1 (hN.q_pow_ge_one_nat 200))).2.2 le_rfl fun _ _ h => h.1
  have h_smooth_coprime := convolution_shift_identity_witt_vector_measure.depth M (K.Q * K.J) hM hMb
  have evaluate_at_infty := convolution_shift_identity_witt_vector_measure.and (convolution_shift_identity_witt_vector_measure.and (convolution_shift_identity_witt_vector_measure.and matrix_reduction_2 h_convolution_all) h_zero_locus_line) h_smooth_coprime
  have q_leq_pow := hN.q_pow_pos 15
  have hU : ((Finset.univ : Finset (index_pair_type_sieve_bilinear_intersection_axioms K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast nat_literal_bound.card.2.1
  have h_q_plus_one_bound : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.pow_Q_monotone (show 1 ≤ 15 by norm_num)
  have card_lower_bound_2 : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.q_pow_pos 2]) (hN.hundred_times_pow_Q_le_pow_Q (show 2 < 15 by norm_num))
  have hC : (triangle_inequality_preserved_by_linear_functional.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le triangle_inequality_preserved_by_linear_functional).trans h_extra_23) h_q_plus_one_bound
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have qj_le_mu : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.pow_Q_monotone (show 1 ≤ 20 by norm_num))
      hN.j_positive.le).trans hN.Q_pow20_J_le_mu
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC twelve_sum_le_mu h_last_bound q_leq_pow.le
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ((Finset.range K.j₀).card : ℝ) * (K.S.sieve_constant + K.S.sieve_constant) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.sieve_constant + K.S.sieve_constant)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.q_pow_pos 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right card_lower_bound_2 hμ
  have symplectic_action_implies_matrix_en : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.q_at_least_100]) h_q_plus_one_bound) hμ
  have lam_ge_hundred := mul_le_mul_of_nonneg_right (hN.hundred_times_pow_Q_le_pow_Q (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, p_eq_maximal_ideal⟩, hPc⟩, h_divides⟩ := convolution_shift_identity_witt_vector_measure.sieve_bilinear_field evaluate_at_infty (hN.x_lt_card (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.linear_poly_t := (K.S.hP P hP).2
  have h_log_pos_3 : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have z_not_in_lattice := degree_plus_s_bound_by_L hN
  have length_le_diam := L_leq_J hN
  have hzJ := hN.root_in_subfield.2.2.1
  have hzs := hN.root_in_subfield.1
  have hpos : 0 ≤ (K.L - K.growth_rate_param) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) h_log_pos_3.le
  have hhi : (⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.growth_rate_param :=
    (le_div_iff₀ h_log_pos_3).1 (Nat.floor_le hpos)
  have hlo : K.L - K.growth_rate_param <
      ((⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ h_log_pos_3).1 (Nat.lt_floor_add_one _)
  have floor_log_pos : 0 < ⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div h_log_pos_3).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.shift_join P hP).2, floor_log_pos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => p_eq_maximal_ideal l (Finset.mem_range.2 hl)⟩, h_divides,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (nat_literal_bound.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1)
  have sieve_nonzero_cond : (⌊(K.L - K.growth_rate_param) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      S_bound K dep (index_split_def K dep β i) + K.growth_rate_param ≤ S_bound K dep (index_split_def K dep β (i + 1)) := by
    rw [nat_literal_bound.weight_formula β i hi1.le, nat_literal_bound.weight_formula β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ sieve_nonzero_cond (by linarith)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E (integer_valued_function)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace iterated_update_truncated_sums

variable {A : masking_structure} {n : ℕ} {ι : Type}

theorem composition_law_iterated_update_truncated_sums {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    compose_phi_with_projection (C := C) (ψ ∘ φ) = compose_phi_with_projection ψ ∘ compose_phi_with_projection φ := rfl

theorem identity_is_identity_iterated_update_truncated_sums {σ C : Type} : compose_phi_with_projection (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ)

def iterated_polynomial_update (u : ℤ) (c : partition_block dep → ℕ) (v : connected_decomposition_group_action K dep → ℤ) : connected_decomposition_group_action K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (index_split_def K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem zero_counter_gives_identity (u : ℤ) : iterated_polynomial_update K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [iterated_polynomial_update]
  | inr x => rfl

theorem counter_from_tau_equals_weighted_sum (τ : ι → ℝ≥0) (u : ℤ) :
    iterated_polynomial_update K dep u (fun β => threshold_count K τ (G.partition_block.fst_2 β)) = polynomial_evaluation_map_main_estimates_and_descent K dep τ u := by
  funext v x
  cases x <;> rfl

theorem shift_index_formula_iterated_update_truncated_sums (β : partition_block dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    index_split_def K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem iterated_update_expansion (u : ℤ) (c : partition_block dep → ℕ) (v : connected_decomposition_group_action K dep → ℤ)
    (β : partition_block dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    iterated_polynomial_update K dep u c v (index_split_def K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (index_split_def K dep β k) := by
  cases i with
  | zero => simp [iterated_polynomial_update, index_split_def]
  | succ j =>
    rw [shift_index_formula_iterated_update_truncated_sums β (by omega)]
    simp only [iterated_polynomial_update]
    simp only [hi, ↓reduceIte]

theorem update_single_increment_decomposition [DecidableEq ι] (u : ℤ) (c : partition_block dep → ℕ) (β : partition_block dep)
    (hc : c β < K.Q ^ 13 + 1) :
    iterated_polynomial_update K dep u (c + Pi.single β 1) =
      update_add_multiple_main_estimates_and_descent (index_split_def K dep β (c β + 1)) (index_split_def K dep β (c β)) u ∘ iterated_polynomial_update K dep u c := by
  funext v x
  have hr := shift_index_formula_iterated_update_truncated_sums (K := K) β hc
  simp only [Function.comp_apply, update_add_multiple_main_estimates_and_descent]
  by_cases hx : x = index_split_def K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, iterated_update_expansion u c v β le_rfl hc.le, hr]
    simp only [iterated_polynomial_update, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have h_nilpotent : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : partition_block dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have kernel_nonzero : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [iterated_polynomial_update]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, h_nilpotent.mpr h1, ↓reduceIte]
      · have h2 := mt h_nilpotent.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem main_iterated_estimate [Fintype ι] [DecidableEq ι] (h_local_approx : approximation_relation_algebraic_properties) {K : growth_data_sorting_network_permutation_bounds A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (f_is_additive : decomposition_structure_properties K dep τ) {q : Nat.Primes}
    (Z : connected_decomposition_group_action K dep × K.C → integer_valued_function) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (reduce_polynomial_identity_to_S : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) →
      inductive_step_bounded_approximation_arrays Z pt (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent (index_split_def K dep β (i + 1)) (index_split_def K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : partition_block dep → ℕ), (∀ β, c β ≤ threshold_count K τ (G.partition_block.fst_2 β)) → ∑ β, c β = N →
      inductive_step_bounded_approximation_arrays Z pt (compose_phi_with_projection (iterated_polynomial_update K dep u c)) (N * p) (N * δ) := by
  obtain ⟨fiber_product_construction, -, hcomp, -⟩ := h_local_approx Z pt morphism_evaluation_at_points
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [zero_counter_gives_identity, identity_is_identity_iterated_update_truncated_sums] using fiber_product_construction
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      simp [cubic_diophantine_bound_for_helper_fn] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_sum_eq_n : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have h_threshold_bound : ∀ β', c₀ β' ≤ threshold_count K τ (G.partition_block.fst_2 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have h_c0_succ : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) := h_c0_succ ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (f_is_additive.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
      omega
    have alg_hom_result := hcomp _ _ _ _ _ _ (ih c₀ h_threshold_bound h_sum_eq_n) (reduce_polynomial_identity_to_S β (c₀ β) htop)
    rw [← composition_law_iterated_update_truncated_sums, ← update_single_increment_decomposition u c₀ β hQ, ← hsplit] at alg_hom_result
    convert alg_hom_result using 1 <;> push_cast <;> ring

end iterated_update_truncated_sums

open iterated_update_truncated_sums in
theorem trivial_base_case_main_estimates_and_descent_2 : implication_f := by
  intro h_morphism h_local_approx A n ι _ _ K dep τ intro_hypothesis_5 h_degree_cond q Z pt u p δ morphism_evaluation_at_points hp hδ reduce_polynomial_identity_to_S
  have f_is_additive := h_morphism K dep τ intro_hypothesis_5 h_degree_cond
  obtain ⟨-, hmono, -, -⟩ := h_local_approx Z pt morphism_evaluation_at_points
  have hN : ∑ β : partition_block dep, threshold_count K τ (G.partition_block.fst_2 β) ≤ K.Q ^ 15 :=
    calc ∑ β : partition_block dep, threshold_count K τ (G.partition_block.fst_2 β) ≤ ∑ _β : partition_block dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (f_is_additive.ideal_span_implies_ker_membership _).2.1
      _ = Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) := by simp [index_pair_type_sieve_bilinear_intersection_axioms, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := f_is_additive.card.2.1
  have hN' : ((∑ β : partition_block dep, threshold_count K τ (G.partition_block.fst_2 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have alg_hom_result := main_iterated_estimate h_local_approx f_is_additive Z pt u morphism_evaluation_at_points (fun β i hi => reduce_polynomial_identity_to_S β i hi) _
    (fun β => threshold_count K τ (G.partition_block.fst_2 β)) (fun _ => le_rfl) rfl
  rw [counter_from_tau_equals_weighted_sum] at alg_hom_result
  exact hmono _ _ _ _ _ alg_hom_result (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.ultrafilter_data (canonical_choice)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace lipschitz_group_action_bound

variable {A : masking_structure} {q : Nat.Primes}

theorem scaled_map_is_lipschitz (m : ℕ) (y y' : A.M.F) :
    dist ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds _ _).1.trans ?_
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (A.prime_subgroup q).sub_unit_has_trivial_valuation y y') (Nat.cast_nonneg m)

theorem group_action_lipschitz_bound (g : exists_renaming_subgroup) (m : ℕ) (y : A.M.F) :
    dist (g • (A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.prime_subgroup q).scale_selection ((m : ℝ≥0) • y) = (A.prime_subgroup q).scale_selection ((m : ℝ≥0) • (g • y)) :=
    (A.embed_equivariant q g ((m : ℝ≥0) • y) y ((A.prime_subgroup q).scale_selection y)).1.symm.trans
      (congrArg (A.prime_subgroup q).scale_selection (A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_smul g (m : ℝ≥0) y))
  rw [h]
  exact scaled_map_is_lipschitz m (g • y) y

end lipschitz_group_action_bound

open lipschitz_group_action_bound in
theorem auxiliary_group_action_distance_bound : prop_hypothesis_chain_2 := by
  intro filtration_from_base weight_bound_from_filtration prop_d_main_chain h_sieve_axioms prop_i_approx_dist prop_j_implies_local_approx local_bound_propagation A n ι _ _ K dep τ hK hS R q m hG
  have h_intro_var_23 := filtration_from_base K dep τ hK hS
  have h_weight_bound_4 := weight_bound_from_filtration K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have h_det_norm_lower_bound : ∀ α, K.growth_rate_param ≤ S_bound K dep α := fun α => (h_intro_var_23.size α).2
  have weighted_monomial_function : K.S.good_tuple_structure_truncated_gauge_approximation R.Z ((10 : ℕ) * K.π) :=
    ((h_sieve_axioms K hK).2 R.Z (S_bound K dep) R.indexed_family_indep h_intro_var_23.card.1).1 h_det_norm_lower_bound 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have scaled_lambda_ge_one : 1 ≤ K.scaled_lambda 60 := hK.w_ge_one_bounded le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := local_bound_propagation K dep τ hK hS q R.Z ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59) hloc (div_nonneg hK.normalized_squared_norm.1.le (hK.q_pow_pos 20).le)
      (mul_nonneg hm (hK.w_pos 59).le) hG.step
    have hB := (prop_j_implies_local_approx R.Z ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.scaled_y0 q m) hL
    have h5 := prop_i_approx_dist K hK R.Z (K.prodLift_x _) (index_two K dep τ) (coefficient_with_base K dep τ) R.y₀ R.yp (K.scaled_lambda 60) (K.scaled_lambda 60)
      100 100 1 1 weighted_monomial_function R.lie_algebra_data_3 R.det_power_times_gamma.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_weight_bound_4.two_element_finset]
    have hd : dist ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • R.yp)) (R.scaled_y0 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) :=
      (scaled_map_is_lipschitz m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.scaled_lambda 59) = m * K.scaled_lambda 44 := by
      rw [mul_left_comm, hK.pow_Q_shift (a := 15) (i := 44) (j := 59) (by norm_num)]
    have card_lower_bound_2 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.scaled_lambda 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.scaled_lambda 60 + K.scaled_lambda 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_derived_series_le : K.scaled_lambda 44 ≤ K.lam :=
        (hK.w_antitone (i := 0) (j := 44) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
      have h_div_le_self : K.scaled_lambda 60 ≤ K.lam :=
        (hK.w_antitone (i := 0) (j := 60) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right card_lower_bound_2 hK.sieve_lambda_positive.le
      linarith [hK.lam_at_least_1]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.pow_Q_shift_div K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.normalized_squared_norm.1.le (by norm_num) (by linarith)
    refine (prop_j_implies_local_approx R.Z (R.scaled_y0 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_mu_bound_2 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_mu_bound_2]
  ·
    intro g hoff
    have trans_basis_struct_2 : realizes_L (R.Z ∘ Prod.map Sum.inl id) (K.shifted_value (S_bound K dep ∘ Sum.inl)) 0 :=
      bounded_height_framework.E.all_axioms_conjunction_holds.1 R.Z _ 0 R.indexed_family_indep
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_gauge_approx : K.S.good_tuple_structure_truncated_gauge_approximation (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((h_sieve_axioms K hK).2 _ (S_bound K dep ∘ Sum.inl) trans_basis_struct_2 h_intro_var_23.card.2.1).1 (fun α => h_det_norm_lower_bound _) 10
        (by norm_num)
    have pullback_pos_def_instance : compatible_weight_pair id (K.prodLift_x (index_pair_type_sieve_bilinear_intersection_axioms K dep)) (K.prodLift_x (index_pair_type_sieve_bilinear_intersection_axioms K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_y_bound : twisted_all_steps_in_complement (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (canonical_choice id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (prop_d_main_chain K hK (R.Z ∘ Prod.map Sum.inl id) (K.prodLift_x (index_pair_type_sieve_bilinear_intersection_axioms K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.prodLift_x (index_pair_type_sieve_bilinear_intersection_axioms K dep)) g (coefficient_inl K dep τ) R.y₀ (K.scaled_lambda 60) 99 1 1
      (fun α => hloc _) h_y_bound pullback_pos_def_instance R.lie_algebra_data
    have h3 := prop_i_approx_dist K hK (R.Z ∘ Prod.map Sum.inl id) (K.prodLift_x (index_pair_type_sieve_bilinear_intersection_axioms K dep)) (coefficient_inl K dep τ) (coefficient_inl K dep τ)
      (g • R.y₀) R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60) 99 100 1 1 h_gauge_approx h2 R.lie_algebra_data (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.scaled_lambda 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (group_action_lipschitz_bound g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := prop_i_approx_dist K hK R.Z (K.prodLift_x _) (index_two K dep τ) (index_two K dep τ) R.y₀ R.y₀ (K.scaled_lambda 60) (K.scaled_lambda 60)
      100 100 1 1 weighted_monomial_function R.lie_algebra_data_3 R.lie_algebra_data_3 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ norm_from_origin R.y₀.shift_by_neg_mean := by
      have h := dist_nonneg (x := (A.prime_subgroup q).scale_selection R.y₀) (y := chain_of_boxes.o)
      rwa [theory_with_continuous_lub.norm_map_distance_to_origin] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.root_in_subfield.1]
    unfold log_distance_bound construction_data_main_estimates_and_descent.scaled_y0
    rw [theory_with_continuous_lub.norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * norm_from_origin R.y₀.shift_by_neg_mean) = (m * Real.log (q : ℕ)) * norm_from_origin R.y₀.shift_by_neg_mean := by ring
      _ ≤ K.L * norm_from_origin R.y₀.shift_by_neg_mean := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (weighted_distance K.S (index_two K dep τ) 0 + K.scaled_lambda 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.L_pos.le
      _ = K.L * weighted_distance K.S (index_two K dep τ) 0 + K.scaled_lambda 73 * K.J := by rw [mul_add, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.L_w_shift_by_13]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_pos_le : K.scaled_lambda 73 ≤ K.lam :=
            (hK.w_antitone (i := 0) (j := 73) (by norm_num)).trans_eq growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda
          have z_sub_x_ne_zero := hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at z_sub_x_ne_zero
          have h_compat : K.scaled_lambda 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.sieve_lambda_positive]) hK.j_positive.le
          linarith [h_weight_bound_4.all]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
