module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_multilinear_estimate
public import Proofs.height_squared_bound
public import Proofs.existence_of_constants
public import Proofs.sieve_auxiliary_monotone
public import Proofs.zmod_shift_decomposition
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.shift_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁)), uniform_random_variable (fun o => (X o, D o)) →
        dist ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
          ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y fun o => shift_modular (X o) (D o)) ≤
          zmod_equidistribution_main.sieve_decay_power sc 3) →
      matrix_word_data.y_common_value (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := main_inequality_bound_2.main_inequality_decay hH
  obtain ⟨C₃, c₃, mem_adjoin_inverse_eval⟩ := existence_of_constants_bounding_2.existence_of_constants_bounding
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q _ h_q_plus_one_bound card_lower_bound_5 J hyp
  classical
  have eval_sum_result : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have not_in_iterated_tower : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (eval_sum_result.trans hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1)
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  by_cases hX : ∃ X : product_finite_type → lifted_state 𝓔 N, uniform_random_variable X
  swap
  · simp only [matrix_word_data.y_common_value, dif_neg hX]
    exact h_e_sq_le_iterate
  obtain ⟨X₀, h_x_nonneg⟩ := hX
  have c_plus_eps_pos : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have spectrum_map_comp : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.epsilon_upper_bound_one_over_hundred]
  have t_plus_s1_ne : 0 < sc.T ^ 10 := pow_pos valuation_subring_integral 10
  have h_meet_step : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ c_plus_eps_pos
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ analytic_approx (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.n_at_least_eight
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos valuation_subring_integral (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, card_aut_eq⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ t_plus_s1_ne]
    linarith
  have h_one_le_n_3 : 1 ≤ N₁ := by
    rw [card_aut_eq]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have h_n_lower_bound : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← card_aut_eq, le_div_iff₀ t_plus_s1_ne] at h
    exact h
  have norm_upper_bound : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← card_aut_eq] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_one_le_n_3
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ t_plus_s1_ne] at h3
    linarith
  obtain ⟨D, h_dual_deriv_2, d_is_integral⟩ := exists_independent_rename (is_norm_on_R2 κ m → ZMod N₁) h_x_nonneg.1
  have hXD : uniform_random_variable (fun o => (X₀ o, D o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_x_nonneg, h_dual_deriv_2, d_is_integral.symm⟩
  have hf : Function.Bijective (fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) => (shift_modular p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((filter_main_bound.zmod_shift_decomposition.shift_bijective 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (filter_main_bound.zmod_shift_decomposition.shift_bijective 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have h_det_unit : uniform_random_variable (fun o => shift_modular (X₀ o) (D o)) :=
    independent_family_measure.indep_fst (E := (fun o => shift_modular (X₀ o) (D o))) (E' := D) (uniform_random_variable.comp hXD (bijective_implies_surjective_on_fintype hf))
  have h_dist_bound_20 : dist ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := hyp N₁ h_n_lower_bound X₀ D hXD
  have hu0 : ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀).step_mean = 0 := (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).mean X₀ h_x_nonneg
  have stabilizer_fixed_point_3 : stabilizer_of_coloring X₀ ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀) := (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).fix X₀ h_x_nonneg
  have h_trace_zero : inner_product_form ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 * norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq
      Q (fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)) card_lower_bound_5 J N₁ h_n_lower_bound norm_upper_bound X₀ D hXD _ hu0 stabilizer_fixed_point_3
  have hnx : norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    mem_adjoin_inverse_eval w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 Q card_lower_bound_5 J _ h_det_unit
  have hsq : norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ^ 2 ≤ inner_product_form ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) := height_pairing_bound.height_squared_bound (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) _ h_det_unit
  have norm_sq_eq_3 : norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀) = norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) := by
    rw [← matrix_word_data.y_common_value_witness (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) X₀ h_x_nonneg, ← matrix_word_data.y_common_value_witness (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (fun o => shift_modular (X₀ o) (D o)) h_det_unit]
  rw [matrix_word_data.y_common_value_witness (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (fun o => shift_modular (X₀ o) (D o)) h_det_unit]
  have cons_le_sum_pairs : 0 ≤ norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) := dist_nonneg
  have h_inner_bound_6 : inner_product_form ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ≤ norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) * norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)).2
  have hvx : norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ≤ norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le cons_le_sum_pairs with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, h_inner_bound_6]) h
  have hsub := (abs_le.1 (cross_inner_product_approx ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀))).2
  have hdist : dist ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X₀) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    rw [dist_comm]
    exact h_dist_bound_20
  have log_bound_8 : norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ^ 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 * norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) + norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) * zmod_equidistribution_main.sieve_decay_power sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [norm_sq_eq_3] at h_trace_zero
    linarith
  have h_ratio_bound_6 : zmod_equidistribution_main.sieve_decay_power sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h_component_weight_3 : zmod_equidistribution_main.sieve_decay_power sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have h_tail_sum_2 : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    norm_num
  have im_lower_bound_relaxation : zmod_equidistribution_main.sieve_decay_power sc 3 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    rw [h_ratio_bound_6, h_component_weight_3]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have eval_sum_nonneg : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_nonneg_tail : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := Real.rpow_nonneg valuation_subring_integral.le _
  have factorial_degree_bound : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have hb : norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ^ 2 ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : zmod_equidistribution_main.sieve_decay_power sc 4 * norm_from_origin ((matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => shift_modular (X₀ o) (D o))) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) h_nonneg_tail
    have h2 : norm_from_origin ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_modular (X₀ o) (D o))) * zmod_equidistribution_main.sieve_decay_power sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 4 :=
      mul_le_mul hnx im_lower_bound_relaxation eval_sum_nonneg factorial_degree_bound
    linarith
  have v_le_bound_expr : 2 * zmod_equidistribution_main.sieve_decay_power sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ^ 2 := by
    rw [h_component_weight_3, h_tail_sum_2]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add valuation_subring_integral _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg valuation_subring_integral.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero h_e_sq_le_iterate (hb.trans v_le_bound_expr)

end spectral_character_approximation.Filter.shift_estimates
