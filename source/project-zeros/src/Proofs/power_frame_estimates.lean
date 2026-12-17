module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_approximation_bound_5
public import Proofs.power_bounds_main_estimate
public import Proofs.shifted_filter_coefficients
public import Proofs.sieve_auxiliary_monotone
public import Proofs.independent_pairing_ops
public import Proofs.independence_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.power_bounds

theorem power_lower_bound_2 {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le analytic_approx hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem power_bound_with_parameters_power_bounds {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_third_3 : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (corollary_Q : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have power_in_span : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have hensel_iteration_witness : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) h_third_3 (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have h_pow_le_pow_56 : 100 ≤ u := le_trans hΘ hensel_iteration_witness
  have reduction_coordinate_height_dichotomy : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [power_in_span]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) hensel_iteration_witness 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have a_le_t_minus_invR_times_J_with_Q : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) h_pow_le_pow_56 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [reduction_coordinate_height_dichotomy] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ corollary_Q (by positivity) (by norm_num)).1 hb'
  have ackermann_bound_by_A : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) h_pow_le_pow_56 4
  have h_growth_bound_13 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [power_in_span]
    norm_num
  have bounded_height_and_index_main_implication : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have nonzero_weight_existence_main_implication_chains_2 : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]
      congr 1
      ring
    have h_deep_component : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := power_lower_bound_2 hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos valuation_subring_integral _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left h_growth_bound_13 (Real.rpow_pos_of_pos valuation_subring_integral _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add valuation_subring_integral]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [power_in_span]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = T := Real.rpow_one T
    have h_ratio_bound_6 : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add valuation_subring_integral]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]
      congr 1
      ring
    have h_deep_component : 400 ≤ T ^ ((728 / 729) : ℝ) := power_lower_bound_2 hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ valuation_subring_integral.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos valuation_subring_integral _).le
    have ceiling_quotient_formula : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have degree_formula_local_embedding_approximation : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have unit_shift_lemma : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [degree_formula_local_embedding_approximation, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this valuation_subring_integral
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := ceiling_quotient_formula.trans unit_shift_lemma
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left h_deep_component hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos valuation_subring_integral _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end spectral_character_approximation.Filter.power_bounds

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_frame_estimate (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
      |matrix_word_data.y_common_value (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) ^ 2 -
          ∑ α : is_norm_on_R2 κ m, weighted_integral_sum_additive_combinatorics_sieve sc.n (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α)| ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  classical
  obtain ⟨algebraic_height_bounds_3, cs, hs⟩ := main_approximation_bound_sieve_constructions_3 hH
  obtain ⟨galois_orbit_finiteness_2, cf, hf⟩ := power_bounds.main_bound_estimate_power_bounds hH
  refine ⟨algebraic_height_bounds_3 + galois_orbit_finiteness_2, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N valuation_bound_submodule_2 ϖ i₀ kl uniform_zero_bound hS 𝓔 kernel_nonzero_2 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q h_log_height_nonneg_2 h_q_plus_one_bound card_lower_bound_5 J
  have h_s_exists := hS.mono (C' := algebraic_height_bounds_3) (c' := cs) (by omega) (by omega)
  have h_finite_4 := hS.mono (C' := galois_orbit_finiteness_2) (c' := cf) (by omega) (by omega)
  have h_trans_3 := hE.mono (c' := cs) (by omega)
  have h_eq_to_matrix := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, pairwise_ord_bounded * sc.T ^ cs ≤ Q i := fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)
  have hQf : ∀ i, pairwise_ord_bounded * sc.T ^ cf ≤ Q i := fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)
  obtain ⟨e0, he0⟩ := kernel_nonzero_2
  haveI : Nonempty (lifted_state 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := exists_independent_rename (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) (modular_update_probability.loc_const ())
  set B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => (U o).1 with b_prime
  set X : product_finite_type → lifted_state 𝓔 N := fun o => (U o).2 with h_set_2
  have hBX : uniform_random_variable (shifted_pair B' X) := hU
  have hB' : uniform_random_variable B' := (indep_pair_iff_probabilistic_independence_bounds_3.1 hBX).1
  have hX : uniform_random_variable X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hBX).2.1
  have hind : Indep B' X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hBX).2.2
  set y := project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with y_def
  set a := y.Y X with h_a_def
  set f := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' with h_f_def
  set polarization_compatibility_structure : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => shift_by_integer_modulus 1 (B' o) (X o) with pol_compat_def
  set b := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y polarization_compatibility_structure with h_polarization_2
  have h_red : matrix_word_data.y_common_value y = norm_from_origin a := matrix_word_data.y_common_value_witness y X hX
  have hb_ne_zero : uniform_random_variable polarization_compatibility_structure := matrix_word_data.composition_preserves_property_predicate_height_bounds shift_map_is_bijective (shifted_pair B' X) hBX
  have h_inner_prod_zero_3 : inner_product_form a f = 0 :=
    zmod_equidistribution_main.cross_modular_distance.independent_random_variables_orthogonal hind.symm (zero_norm_implies_special_property (y.mean X hX)) (y.fix X hX) (W_Z_satisfies_predicate hB'.1)
  have h_norm_bound_13 := hs w sc g h_trans_3 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound h_s_exists 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q hQs card_lower_bound_5 J B' X hBX
  have h_morphism_eval_4 := hf w sc g h_eq_to_matrix ε Θ r κ m N ϖ i₀ kl uniform_zero_bound h_finite_4 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q hQf card_lower_bound_5 J B' X hBX
  have hBc := (indep_pi_iff (E := fun α ω => polarization_compatibility_structure ω α)).1 hb_ne_zero
  have h_aux_6 : ∀ α, (J α).Y (fun o => polarization_compatibility_structure o α) ∈ zero_valued_set w.A (fun o => polarization_compatibility_structure o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : norm_from_origin b ^ 2 = ∑ α, norm_from_origin ((J α).Y fun o => polarization_compatibility_structure o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact zmod_equidistribution_main.independence_norm_misc.prod_sum_2 hBc.2 h_aux_6 h_aux_6
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) field_descent_to_polynomial
  have hΘ := hS.hundred_le_Theta
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
  have h_card_le_m : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.kappa_le_theta_3 (by linarith) (by positivity) (by linarith)
  have h_ramification_tower : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.chain_edge_lengths_positive.le) valuation_subring_integral.le
  set G := ∑ α : is_norm_on_R2 κ m, weighted_integral_sum_additive_combinatorics_sieve sc.n (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) with h_iterative_join_3
  have h_kernel_4 : |norm_from_origin b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, h_iterative_join_3, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).squared_norm_approx_error_bound w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right h_card_le_m h_ramification_tower
  have valuation_bound_3 : norm_from_origin b ≤ Θ ^ 4 := filter_coefficient_and_approximation.approximation_error_bound_filter_coefficient_and_approximation hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle hS J polarization_compatibility_structure hb_ne_zero
  have hf2 : norm_from_origin f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hB'.1
    rw [uniform_random_variable.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    calc ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => card_lower_bound_5 α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right h_card_le_m ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have h_frac_tail_le_one : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 := sc9_le_one sc 5
  have tail_sum_nonneg_2 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := sc9_nonneg sc 5
  have hA2 : norm_from_origin (a ⊞₂ f) ^ 2 = norm_from_origin a ^ 2 + norm_from_origin f ^ 2 := by
    rw [norm_sq_expansion, h_inner_prod_zero_3]
    ring
  have etale_lifting_3 : norm_from_origin (b ⊞₂ f) ^ 2 = norm_from_origin b ^ 2 + norm_from_origin f ^ 2 + 2 * inner_product_form b f := norm_sq_expansion b f
  have hd : |norm_from_origin (a ⊞₂ f) - norm_from_origin (b ⊞₂ f)| ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ zmod_equidistribution_main.sieve_decay_power sc 5
    exact (abs_dist_sub_le _ _ 0).trans h_norm_bound_13
  set A := norm_from_origin (a ⊞₂ f) with norm_origin_def
  set bounded_analytic_matrix_approximation := norm_from_origin (b ⊞₂ f) with h_bounded_approx
  have h_poly_coeff_nonneg : 0 ≤ A := norm_nonneg_normed_cone_structure_3 _
  have h_norm_nonneg : 0 ≤ bounded_analytic_matrix_approximation := norm_nonneg_normed_cone_structure_3 _
  have hAB : |A ^ 2 - bounded_analytic_matrix_approximation ^ 2| ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * (2 * bounded_analytic_matrix_approximation + 1) := by
    have h1 : A ^ 2 - bounded_analytic_matrix_approximation ^ 2 = (A - bounded_analytic_matrix_approximation) * (A + bounded_analytic_matrix_approximation) := by ring
    have h_single_le_sum : A ≤ bounded_analytic_matrix_approximation + zmod_equidistribution_main.sieve_decay_power sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + bounded_analytic_matrix_approximation)]
    calc |A - bounded_analytic_matrix_approximation| * (A + bounded_analytic_matrix_approximation) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * (A + bounded_analytic_matrix_approximation) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * (2 * bounded_analytic_matrix_approximation + 1) := mul_le_mul_of_nonneg_left (by linarith) tail_sum_nonneg_2
  have h_sq_bound_4 : bounded_analytic_matrix_approximation ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [etale_lifting_3]
    have h1 : norm_from_origin b ^ 2 ≤ Θ ^ 8 :=
      calc norm_from_origin b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 b) valuation_bound_3 2
        _ = Θ ^ 8 := by ring
    have h2 : inner_product_form b f ≤ 1 := le_trans (le_abs_self _) (h_morphism_eval_4.trans h_frac_tail_le_one)
    linarith
  have h_third_3 : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.theta_power_le_threshold
  have h_sum_log_bound_3 := power_bounds.power_bound_with_parameters_power_bounds field_descent_to_polynomial hΘ h_third_3 sc.chain_edge_lengths_positive.le hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.2.2 h_norm_nonneg h_sq_bound_4
  have key : norm_from_origin a ^ 2 - G = (A ^ 2 - bounded_analytic_matrix_approximation ^ 2) + 2 * inner_product_form b f + (norm_from_origin b ^ 2 - G) := by
    rw [hA2, etale_lifting_3]
    ring
  rw [h_red, key]
  have h3 := abs_add_three (A ^ 2 - bounded_analytic_matrix_approximation ^ 2) (2 * inner_product_form b f) (norm_from_origin b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : zmod_equidistribution_main.sieve_decay_power sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB h_morphism_eval_4
  nlinarith

end spectral_character_approximation.Filter
