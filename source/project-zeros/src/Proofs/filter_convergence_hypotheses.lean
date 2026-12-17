module

public import Proofs.sieve_existence_statement
public import Proofs.filter_main_bounds
public import Proofs.entropy_shift_inequality
public import Proofs.sieve_approximation_existence_2
public import Proofs.entropy_lower_bound_2
public import Proofs.le_transitivity_bound
public import Proofs.sieve_auxiliary_monotone
public import Proofs.sieve_log_bounds
public import Proofs.uniform_prime_existence
public import Proofs.norm_truncation_lemmas
public import Proofs.filter_complexity_bound
public import Proofs.step_function_partition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem filter_convergence_from_two_hypotheses (hH : uniform_nonempty_property) (hR : local_uniqueness_property) : main_existence_statement_sieve_constructions := by
  obtain ⟨h_sieve_result_6, h_approx_cond_14⟩ := main_existence_theorem_sieve_constructions_2
  obtain ⟨C1, c1, h1⟩ := filter_main_upper_bound
  obtain ⟨nonarchimedean_absval_properties, four_element_fin_vector, h4⟩ := main_existence_theorem_sieve_constructions_4 hH hR
  obtain ⟨denominator_clearing, linear_bound_coefficient, h5⟩ := main_approximation_existence_sieve_constructions hH
  obtain ⟨monomial_decomposition, main_classification_result, h7⟩ := main_lower_bound_on_entropy hH
  obtain ⟨residue_norm_map, cn, hn⟩ := main_existence_theorem_sieve_constructions_3
  obtain ⟨Cb, hb⟩ := filter_complexity_bound
  obtain ⟨carlson_lucks_ideal, int_to_rat_coe, hq⟩ := uniform_Q_existence hH (linear_bound_coefficient + main_classification_result)
  refine ⟨h_sieve_result_6 + C1 + nonarchimedean_absval_properties + denominator_clearing + monomial_decomposition + residue_norm_map + Cb + carlson_lucks_ideal + 1, c1 + four_element_fin_vector + linear_bound_coefficient + main_classification_result + cn + int_to_rat_coe, ?_⟩
  generalize h_c_def_3 : h_sieve_result_6 + C1 + nonarchimedean_absval_properties + denominator_clearing + monomial_decomposition + residue_norm_map + Cb + carlson_lucks_ideal + 1 = C
  generalize h_c_def_4 : c1 + four_element_fin_vector + linear_bound_coefficient + main_classification_result + cn + int_to_rat_coe = c
  intro w sc g sieve_card_bound h_det_norm_lower_bound hΛ h_omega_tendsto ε Θ r κ hε eps_le_tenth hη hκ hrn r_le_theta kappa_le_theta h_param_16 h_intro_35 h_theta_ge_100 h_c_le_theta h_third_3 ϖ i₀ kl uniform_zero_bound
    exists_compatible_beta h_bdd_support hϖ h_coeff_integrality kl_lower_bound N valuation_bound_submodule_2 hN h_lattice_norm_bound m hm1 h_m_le_n_3
  have hE : filter_condition_structure c sc g := ⟨sieve_card_bound, h_det_norm_lower_bound, hΛ, h_omega_tendsto⟩
  have hS : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound :=
    ⟨hε, eps_le_tenth, hη, hκ, hrn, hm1, h_m_le_n_3, r_le_theta, kappa_le_theta, h_param_16, h_intro_35, h_theta_ge_100, h_c_le_theta, h_third_3, exists_compatible_beta, h_bdd_support, hϖ, h_coeff_integrality, kl_lower_bound, hN,
      h_lattice_norm_bound⟩
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_kappa_ge_one : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_m_le_theta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_m_le_n_3) r_le_theta
  obtain ⟨E, h_e4_nonzero, hinj, h_sum_elim_comp, h_in_field_range, pairwise_ord_bounded_ge_one, h_log_pow_eq, hreg⟩ :=
    h_approx_cond_14 C (by omega) Θ κ m N h_kappa_ge_one hm1 h_theta_ge_100 h_c_le_theta kappa_le_theta h_m_le_theta h_lattice_norm_bound
  refine ⟨curried_finset_map E, h_e4_nonzero, hinj, h_in_field_range, fun R hR1 valuation_compat => ?_⟩
  have h_ev_eq : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (nnreal_power_monotone ϖ h_defect_lower_bound ha) hR1
  have bounded_height_and_index_main_implication : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have h_matroid_closure_2 := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) E hreg
    h_sum_elim_comp hinj _ h_in_field_range h_log_pow_eq R (h_ev_eq (by omega)) valuation_compat
  rw [bounded_height_and_index_main_implication] at h_matroid_closure_2
  refine ⟨h_matroid_closure_2.1, ?_⟩
  intro N₁ h_n1_nonneg_2 hN₁ hN₁' h_main_hypothesis_4 ζ hζ
  obtain ⟨Q, h_log_height_nonneg_2, h_q_plus_one_bound, card_lower_bound_5, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound
    (hS.mono (by omega) (by omega)) h_main_hypothesis_4 _ pairwise_ord_bounded_ge_one h_log_pow_eq
  have pairwise_ord_bounded_nonneg : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have h_linear_bound_7 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ linear_bound_coefficient ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (sieve_T_power_monotone sc pairwise_ord_bounded_nonneg (by omega)) h_q_plus_one_bound
  have h_upper_bound_14 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ main_classification_result ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (sieve_T_power_monotone sc pairwise_ord_bounded_nonneg (by omega)) h_q_plus_one_bound
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => card_lower_bound_5
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    (curried_finset_map E) hinj _ h_in_field_range h_log_pow_eq R (h_ev_eq (by omega)) valuation_compat N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound
    (hS.mono (by omega) (by omega)) (curried_finset_map E) hinj _ h_in_field_range h_log_pow_eq (fun _ => Q) h_linear_bound_7 hQl J
  have n_k_plus_deriv_le_degree_bound := d2 N₁ hN₁ (le_trans (power_bound_monotone_sieve_constructions sc hε (by omega) (by omega)) hN₁') h_main_hypothesis_4 ζ hζ
  have p_adic_quotient_comp := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    (curried_finset_map E) hinj _ h_in_field_range h_log_pow_eq pairwise_ord_bounded_nonneg (fun _ => Q) h_upper_bound_14 hQl J h_main_hypothesis_4 R (h_ev_eq (by omega)) valuation_compat
  obtain ⟨h_v_nonneg, norm_sq_eq_3⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound
    (hS.mono (by omega) (by omega)) (curried_finset_map E) hinj _ h_in_field_range h_log_pow_eq R (h_ev_eq (by omega)) valuation_compat
  have h_mul_le_eps := sieve_auxiliary_monotone_in_k sc 5
  have valuation_ring_result := d1
  have rel_tendsto_zero := Le.monotone_first n_k_plus_deriv_le_degree_bound h_mul_le_eps
  have d3_trans := d3.trans h_mul_le_eps
  have hsup := le_le_transitivity_bound (shift_modular (𝓔 := curried_finset_map E) (N₁ := N₁)) (filter_refinement (w := w) (curried_finset_map E) N ϖ R)
    (project_shifted_filter (N := N) (Q := fun _ => Q) (curried_finset_map E) fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
    (5 * m : ℝ≥0)
    (h_complexity_nn := 5 * κ * (triangular_number_shifted m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * zmod_equidistribution_main.sieve_decay_power sc 6) valuation_ring_result rel_tendsto_zero d3_trans (fun X hX => by
      have a := h_matroid_closure_2.2 X hX
      have b := p_adic_quotient_comp X hX
      ring_nf at a b h_mul_le_eps ⊢
      linarith)
  have h_sum_log_bound_3 := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (zmod_equidistribution_main.sieve_decay_power sc 6)
    (matrix_word_data.y_common_value (filter_refinement (w := w) (curried_finset_map E) N ϖ R)) hε eps_le_tenth hκ hm1 h_m_le_n_3 (by norm_num) (sc9_nonneg sc 6)
    (sc9_le_one sc 6) h_v_nonneg (by rw [mul_comm]; exact norm_sq_eq_3)
  exact ⟨hsup.1, fun A X h_mul_le_16 => (hsup.2 A X h_mul_le_16).trans h_sum_log_bound_3⟩

theorem filter' (hH : uniform_nonempty_property) : main_existence_statement_sieve_constructions :=
  filter_convergence_from_two_hypotheses hH (galois_number_field_property_alt hH)

end spectral_character_approximation.Filter
