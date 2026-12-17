module
public import Proofs.weighted_function_bound
public import Proofs.sieve_equidistribution_bound
import Proofs.dist_sum_product_bound
import Proofs.gauss_sum_injectivity
import Proofs.cone_product_approximation
import Proofs.cone_approximation_estimate
import Proofs.weight_truncation_vanishing
import Proofs.scaled_vector_cone_identity
import Proofs.approximation_error_bound_8
import Proofs.scalar_lipschitz_cone_bound
import Proofs.decay_cone_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.distance_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

open Classical in
theorem lead_from_matrix : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {local_embedding : Φ × Fin (r + 1) → grid_function_type},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    (∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)) →
    (∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) → (∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) →
    sc.ω.weight_exception_sum_bound (1 / 8) fun P => ∀ E : product_finite_type → integral_section_main Φ β r → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      dist (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaled_height h * total_step_count β r))⁻¹ •
        fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset i)))
          (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution P sc.n three_point_finset (fun i => some (three_point_finset i)) (Real.toNNReal (scaled_height h * total_step_count β r))
            (fun _ => (total_step_count β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => weighted_function_existence.weighted_function_construction h η β r local_embedding) E)
          (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (0, 1)) : (w.core P).W'.M.F))
        ((1 : ℝ≥0) • sieve_equidistribution.conditional_main_term P sc.n (fun φ l => (apply_scaled_map (β := β) h η local_embedding (φ, l)).iterative_join h η) E (some 0)) ≤
      (C * zmod_equidistribution_main.sieve_decay_power sc 5 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
  obtain ⟨c₄, h₄⟩ := cone_approximation_and_weight_bounds.existence_of_constant_for_main_estimate_cone_approximation_and_weight_bounds
  obtain ⟨c₁, h₁⟩ := cone_approximation_and_weight_bounds.existence_of_truncation_decomposition
  obtain ⟨c₆, h₆⟩ := cone_approximation_and_weight_bounds.main_existence_with_decay
  refine ⟨max c₄ (max c₁ c₆), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc local_embedding hN quadratic_fourier_bound hst hle hoff
  have mono_max_left := quadratic_fourier_bound.mono (le_max_left c₄ (max c₁ c₆))
  have hR₁ := quadratic_fourier_bound.mono ((le_max_left c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  have h_r_pow_six := quadratic_fourier_bound.mono ((le_max_right c₁ c₆).trans (le_max_right c₄ (max c₁ c₆)))
  obtain ⟨h_monomial_in, h_coeff_integrality, term_llixxv⟩ := h₆ hN h_r_pow_six hst hle hoff
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.zero_of_all (ω := sc.ω) fun P hP => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  obtain ⟨h_aeval_in_p_2, -, -, -, -, log_height_bound_9, h_sum_bound_3⟩ := h₄ hN mono_max_left P hP
  obtain ⟨hcard, existence_special_eigenvector, ℓ, prime_three_element, hℓ⟩ := cone_approximation_and_weight_bounds.prime_three_element_existence P h_card_bound_8
  choose L h_analytic_on_ball h_good_structure_bound hLc field_element using h₁ hN hR₁ hst hle hoff P hP
  have hr : 1 ≤ r := hN.h_r_ge_one_2
  have hη : 0 < η := hN.h_eta_pos_4
  have hh : 0 < h := hN.h_pos
  have a_not_mem_w : 0 ≤ scaled_height h := by unfold scaled_height; positivity
  have val_div_lt_q : ∀ α, (L α).a = Real.toNNReal (scaled_height h) := fun α => by rw [← h_analytic_on_ball α, Real.toNNReal_coe]
  have hX : fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset i)))
        (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution P sc.n three_point_finset (fun i => some (three_point_finset i)) (Real.toNNReal (scaled_height h * total_step_count β r))
          (fun _ => (total_step_count β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => weighted_function_existence.weighted_function_construction h η β r local_embedding) E)
        (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (0, 1)) =
      fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset i)))
        (fun v => span_of_finset_pairwise Finset.univ fun b => cone_family_by_option_int (w.sys P h_card_bound_8) sc.n ((L b).a • is_rat_approximation_projection_norm_quasirandom_bounds.weight_function_linear (ceiling_step_count β r) (L b).b (L b).c)
          (fun o l => E o (b, l)) (ℓ v)) (option_int_type.mk_word (P : ℕ) (some 0)) := by
    rw [cone_approximation_and_weight_bounds.equivalence_of_two_counting_expressions P h_card_bound_8 _ _ _ _ h_monomial_in hE ℓ hℓ, existence_special_eigenvector]
    simp only [cone_approximation_and_weight_bounds.scaled_vector_identity_cone_approximation_and_weight_bounds hr, val_div_lt_q, h_good_structure_bound, hLc]
  have spectrum_map_composition_2 := cone_approximation_and_weight_bounds.dist_sum_product_bound (w.sys P h_card_bound_8) w.rational_linear_map_integrality sc.n_at_least_one h_card_bound_8 h_aeval_in_p_2 L hcard ℓ prime_three_element
    (fun b j μ hμ => field_element b j μ hμ) hE (some 0)
  rw [← hX] at spectrum_map_composition_2
  simp only [val_div_lt_q, h_good_structure_bound, hLc, Real.coe_toNNReal _ a_not_mem_w] at spectrum_map_composition_2
  have hK : (span_of_finset_pairwise Finset.univ fun b => cone_family_by_option_int (w.sys P h_card_bound_8) sc.n
        (lattice_approximation_constructions.tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((local_embedding b).iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding b j k) h η))
        (fun o l => E o (b, l)) (some 0)) =
      sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun b => lattice_approximation_constructions.tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((local_embedding b).iterative_join h η)
        (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding b j k) h η)) E (some 0) := by
    unfold sieve_equidistribution.conditional_main_term
    rw [dif_pos h_card_bound_8]
  rw [hK] at spectrum_map_composition_2
  have ext_2 := cone_approximation_and_weight_bounds.cone_approximation_error_bound_cone_approximation_and_weight_bounds (w := w) P _ (fun φ l => (apply_scaled_map (β := β) h η local_embedding (φ, l)).iterative_join h η)
    h_coeff_integrality term_llixxv ((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaled_height h * total_step_count β r))⁻¹) (by positivity : (0 : ℝ) ≤ 10 * η)
    (fun φ l j μ => cone_approximation_and_weight_bounds.approximation_error_bounded_by_ten_eta hN hle hoff φ l j μ) hE
  rw [one_smul]
  refine (dist_triangle _ (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaled_height h * total_step_count β r))⁻¹) •
    sieve_equidistribution.conditional_main_term (w := w) P sc.n (fun b => lattice_approximation_constructions.tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((local_embedding b).iterative_join h η)
      (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding b j k) h η)) E (some 0)) _).trans ?_
  refine (add_le_add ((cone_approximation_and_weight_bounds.dist_scalar_mult_bound P _ _ _).trans
    (mul_le_mul_of_nonneg_left spectrum_map_composition_2 (by positivity))) ext_2).trans ?_
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by
    have : 1 ≤ total_step_count β r := by unfold total_step_count; omega
    exact_mod_cast this
  have hA : (0 : ℝ) < 3 * scaled_height h * (total_step_count β r : ℝ) := by unfold scaled_height; positivity
  have max_coefficient_norm : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scaled_height h * total_step_count β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * scaled_height h * (total_step_count β r : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [max_coefficient_norm]
  have h_card_roots_eq_deg : Fintype.card (integral_section_main Φ β r) = Fintype.card (Φ × Fin (r + 1)) * (ceiling_step_count β r + 1) := by
    simp [integral_section_main, Fintype.card_prod]
  have b_mul_m_eq_one : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := by
    rw [h_card_roots_eq_deg]
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have omega1_relation : (0 : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := Nat.cast_nonneg _
  have m_le_m_sq : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ ((Fintype.card (integral_section_main Φ β r) : ℝ) + 1) *
      Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (integral_section_main Φ β r)) with h0 | hpos
    · rw [h0]; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := by exact_mod_cast hpos
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_one] at h2
      nlinarith
  have hs0 : 0 ≤ Real.sqrt (lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) := Real.sqrt_nonneg _
  have b_mem_m : 0 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) := Real.sqrt_nonneg _
  have ceiling_quotient_formula : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤
      ((Fintype.card (integral_section_main Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) *
        Real.sqrt (lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) :=
    mul_le_mul_of_nonneg_right (b_mul_m_eq_one.trans m_le_m_sq) hs0
  have degree_formula_local_embedding_approximation : ((Fintype.card (integral_section_main Φ β r) : ℝ) + 1) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) *
        Real.sqrt (lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤
      Real.sqrt (Fintype.card (integral_section_main Φ β r)) * (zmod_equidistribution_main.sieve_decay_power sc 1 * (3 * scaled_height h * (total_step_count β r : ℝ))) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_sum_bound_3 b_mem_m]
  have unit_shift_lemma : (3 * scaled_height h * (total_step_count β r : ℝ))⁻¹ *
      ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * Real.sqrt (lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n)) ≤
      zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) / 2 := by
    rw [inv_mul_le_iff₀ hA]
    nlinarith [ceiling_quotient_formula, degree_formula_local_embedding_approximation]
  have h_exp_identity : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.sc_T_lower_bound]) (by norm_num)
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (le_trans (by norm_num) h_card_bound_8)
  have hx0 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_x_le_theta : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ r * Θ := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (integral_section_main Φ β r) : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ))) ≤
      Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) := by
    rw [Real.sqrt_mul omega1_relation, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h_x_le_theta) b_mem_m
  have pair_four_eq_neg_2 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 10 * η)
  have pair_five_eq_inv := mul_le_mul_of_nonneg_right h_exp_identity b_mem_m
  nlinarith [unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, b_mem_m, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]

end spectral_character_approximation.main_sieve_estimate.distance_bound
