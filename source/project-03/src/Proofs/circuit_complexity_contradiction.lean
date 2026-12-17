module

public import Proofs.flatness_lattice_evaluation

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open bounded_approximation_arrays

theorem rename_option_to_sum (h₁ : dyadic_decomposition_complexity_conjecture) (h₂ : spanning_set_decomposition_conjecture) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := step_three h₁ h₂
  obtain ⟨cp, hp⟩ := existence_of_injective_encoding_scheme
  obtain ⟨e', opaque_ten_hypothesis_implication_chain, par⟩ := existence_of_large_exponent ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, embed_real_to_complex_complex_exponential_fundamentals, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, xC, W⟩ := convex_combination_toward_point e'
  have secondary_classification_result : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) opaque_ten_hypothesis_implication_chain).trans embed_real_to_complex_complex_exponential_fundamentals
  obtain ⟨C₁, sc_nnreal⟩ := perturbed_point c2 secondary_classification_result four_element_fin_vector xC matrix_divisibility_implies_subspace_preservation W
  obtain ⟨C₂, X⟩ := exists_frame_dual (c2.trans ((Nat.le_self_pow (by omega) c).trans secondary_classification_result)) sc_nnreal
  obtain ⟨C₃, Y⟩ := exists_frame_bound (by omega) c2 embed_real_to_complex_complex_exponential_fundamentals four_element_fin_vector xC matrix_divisibility_implies_subspace_preservation W sc_nnreal
  obtain ⟨n₁, β, K', K0, q⟩ := existence_of_approximation_circuit_complexity_encoding_2 h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.C0prime_lower_bound h.n0_cubed_le_n
  obtain ⟨ε⟩ := free_module_additive_equiv P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.quadratic_fourier_condition h.l1 P.H.succ_pos h.height_plus_one_le_two_pow_bit h.bit_length_le_threshold h.q_times_H1_times_exp_le_H1_pi
    (le_trans (by omega) h.H1_pi_plus_terms_le_exp_T) h.cp_log_q_times_H1_pi_le_q_times h.counting_function_upper_bound_choice_cardinality_bounds
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.option_eval_logheight × Bool ⊕ Fin P.semiconj_map)
    (β := bool_vec P.T) (by simpa [add_assoc] using h.H1_pi_plus_terms_le_exp_T)
  have c0 : card Val.valuation_trivial.full_partition_conditions = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@circuit_element Val.valuation_trivial) = 6561 := by rw [card_formula_circuit_complexity_encoding_2, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, height_one_spectrum_at_five, v6, colon_bound⟩ := L Val.valuation_trivial P.D₁ 1 (P.l + 1) P.I₁ P.Co P.theta_span_condition_cyclotomic_field_height_bounds P.no (a * P.I₁ + 1) P.γ₁ P.p_adic_field_data
    Val.val_domain_valid_circuit_complexity_encoding_2 h.one_le_I1 h.three_le_two_pow_I1 h.one_le_Co_choice_cardinality_bounds_2 h.K_Co_le h.n0_pow3_le_no h.no_divides_two_pow h.K_no_le_two_pow h.K_Co_no_le_D1 h.one_le_gamma1 h.gamma1_le_two_pow_I1 le_rfl (cf ▸ h.six561_a_I1_lt_pow)
  have countable_polynomial : card (P.bundle ⟨a, e, K, n₀, cp⟩ ε ψ cn).place_type_measure_minkowski_constructions = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) := by simp
  refine main_contradiction_circuit_complexity_encoding (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.sum_times_n_le_D)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(count_monotone_decreasing_in_discriminant h.norm_quotient_bound h.D1 _).trans (height_one_spectrum_at_five z).1, (height_one_spectrum_at_five z).2⟩) (fun f hf => ?_)
    fun j => canonical_chain h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.two_pow_aI1_gamma1_le_two_pow_l (cf ▸ h.linear_sum_le_q1) h.a_plus_1000_le_q1 h.l_plus_one_le_q1) ε ψ cn j
  exact main_existence_theorem_circuit_complexity_encoding_2 (𝓛 := P.bundle ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.dual_pair_separation _, P.eq_pow_two_4, 1, 1, P.c₁, P.σ₁⟩)
    (colon_bound P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.W_x_T_l))) h.parameter_y_at_least_one
      (countable_polynomial ▸ h.exp_l_times_expression_le_y) rfl h.nine_times_y_times_exp_le_T_prime h.exp_k_a_I1_times_sigma1_le_n1 h.D1 rfl (flatness_base_case h) h.c1_plus_exp_times_n1_times_poly_le h.opaque_predicate_holds_for_scaled_count (countable_polynomial ▸ h.double_linear_exponential_bound)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.exponential_size_bound h.product_le_exponential (by positivity) h.card_le_two_pow_threshold h.height_plus_one_le_two_pow_bit h.valuation_subring_integral h.bit_length_le_threshold
    h.complex_expression_le_bound h.bound_le_two_pow_threshold

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
