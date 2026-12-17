module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.complex_prop_sieve
public import Proofs.fiber_cardinality_sieve_2
public import Proofs.good_point_box_construction
public import Proofs.key_analytic_inequality
public import Proofs.bounded_index_compression_ratio
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_decay_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_decay_prop : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q Q₂ q₂ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → h * sc.T ^ 2 * Q₂ ≤ Q → h_real_value ≤ Real.log integral_fixed_point_structure →
    Real.log integral_fixed_point_structure ≤ US → 2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_real_value ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ ζ₂ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₂ x)) →
        Le zmod_shift_add (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ₂ x).toapproximation_data_field_sieve_construction)
          ((C * zmod_equidistribution_main.sieve_decay_power sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

set_option maxHeartbeats 800000 in
theorem main_decay_prop_holds : main_decay_prop := by
  obtain ⟨cH, symmetric_block_matrix_construction, hH⟩ := main_prop_holds_main_sieve_estimate_3
  obtain ⟨scalar_multiple_of_set_sequence, pair_zmod_function_space, h_is_open_t⟩ := main_error_bound_proof
  obtain ⟨cS, admissible_sublattice, hCS, h_smooth_number_bound⟩ := key_inequality_proposition.key_inequality_prop_holds
  refine ⟨max cH (max scalar_multiple_of_set_sequence cS), 2 * |symmetric_block_matrix_construction| + |pair_zmod_function_space| * admissible_sublattice + |pair_zmod_function_space|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q Q₂ q₂ _ _ _ _ R₀ hN hR bounded_section_degree hQ hA1 hA2 coeff_map_2 hB1 etale_lifting_3 p_adic_instances hY
    integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hR₀ h_r0_upper_bound J ζ₂ hζ₂
  have h_poly_identity := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) hR
  have hRT := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN h_poly_identity bounded_section_degree hQ hA1 hA2 coeff_map_2 hB1 etale_lifting_3 p_adic_instances hY hR₀ h_r0_upper_bound J
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hMod := valuation_ordering_from_box_construction (q' := Q) hN.h_pos hN.h_r_ge_one_2 R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) le_rfl
  have ha : 0 ≤ 2 / (scaled_height h * total_step_count β r) := by
    have hh := hN.h_pos
    unfold scaled_height
    positivity
  have h_analyticity_2 := h_is_open_t (σ := integral_section_main Φ β r) (g := compute_scaled_config (β := β) h η k₀) hRT.env hRT.theorem_sieve_with_prime_q0
    (fun x => bounded_index_compression.bounded_coefficient_property_small_beta hN.h_pos hN.h_eta_pos_4 hN.beta_pos_x hN.beta_bound_4 hN.h_r_ge_one_2 hN.k_nonpositive x)
    integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one etale_lifting_3 p_adic_instances hRT.us_le_sc_bound ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · haveI : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    refine ⟨h_analyticity_2.1, fun A X _ => ?_⟩
    have hA : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) = 0 := by rw [omega1_relation]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation
  have h_log_le_u : 0 ≤ Real.log (integral_fixed_point_structure : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne integral_fixed_point_structure))
  have h_set_eq : Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) = Fintype.card (integral_section_main Φ β r) * Real.log integral_fixed_point_structure := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_power_ineq_6 : (0 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) := by rw [h_set_eq]; positivity
  have hS1 : Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) ≤ Fintype.card (integral_section_main Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_set_eq]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h_power_ineq_6
  have sl_condition := h_smooth_number_bound hN hRS hM1 hS0 hS1
  have h_sum_bound_3 : ∀ {k k' : ℕ}, k ≤ k' → zmod_equidistribution_main.sieve_decay_power sc k ≤ zmod_equidistribution_main.sieve_decay_power sc k' := fun hk => by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have h_pow_five : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have pow_le_pow_5 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have pow_le_pow_base : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := h_sum_bound_3 (by norm_num)
  have h_pow_ineq_12 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := h_sum_bound_3 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (Fintype.card (integral_section_main Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : symmetric_block_matrix_construction * zmod_equidistribution_main.sieve_decay_power sc 6 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤
      |symmetric_block_matrix_construction| * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self symmetric_block_matrix_construction) pow_le_pow_base pow_le_pow_5 (abs_nonneg _)) hs
  have a2 : symmetric_block_matrix_construction * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤
      |symmetric_block_matrix_construction| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : pair_zmod_function_space * (2 / (scaled_height h * total_step_count β r) + 2 * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (Fintype.card (integral_section_main Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)))) ≤
      |pair_zmod_function_space| * (admissible_sublattice * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left sl_condition (abs_nonneg _))
  have a_le_t_minus_invR_times_J_with_Q : pair_zmod_function_space * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤
      |pair_zmod_function_space| * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self pair_zmod_function_space) h_pow_ineq_12 h_pow_five (abs_nonneg _)) hs
  have intro_hypothesis_4 : |symmetric_block_matrix_construction| ≤ 2 * |symmetric_block_matrix_construction| + |pair_zmod_function_space| * admissible_sublattice + |pair_zmod_function_space| := by
    have := abs_nonneg pair_zmod_function_space
    have := mul_nonneg (abs_nonneg pair_zmod_function_space) hCS
    linarith [abs_nonneg symmetric_block_matrix_construction]
  have ackermann_bound_by_A : |symmetric_block_matrix_construction| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) ≤
      (2 * |symmetric_block_matrix_construction| + |pair_zmod_function_space| * admissible_sublattice + |pair_zmod_function_space|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right intro_hypothesis_4 hp) hs
  refine matrix_word_data.le_monotone_in_delta h_analyticity_2 ?_
  linarith [a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A]

end spectral_character_approximation.main_sieve_estimate.main_decay_estimate
