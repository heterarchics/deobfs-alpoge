module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.zeta_function_bound
public import Proofs.sieve_zeta_extension
public import Proofs.spectral_gap_equidistribution
public import Proofs.character_sum_smooth_bound
public import Proofs.threshold_inequalities
public import Proofs.approximation_transfer_2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem existence_of_uniqueness_threshold (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ ζ ζ' : ∀ α, structure_with_cell_distance_bound w sc (q α) (approx_bound_fn h η P α),
      corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_threshold, C₀, hS⟩ := existence_of_bounded_approximation_zero_shift hH
  refine ⟨h_threshold, C₀, 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hS ce hce
  refine ⟨max c₁ 6000, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq ζ ζ'
  have hΘ : 100 ≤ Θ := s.step.ge
  have h_scaled_bound_le_threshold : Θ ^ 6000 ≤ sc.T :=
    (pow_le_pow_right₀ (by linarith) (le_max_right c₁ 6000)).trans s.step.pow_le
  have hsup := (hc₁ (w := w) (U := sc.T / 4) hx (partial_rref_form.mono hx (le_max_left _ _) le_rfl le_rfl s) hm le_rfl).1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hT : (0 : ℝ) < sc.T := by linarith
  have reindex_valuation : ∀ α, corner_distance_structure (ζ α).toapproximation_data_field_sieve_construction (ζ' α).toapproximation_data_field_sieve_construction (2 / sc.T) := by
    intro α
    have hb : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
      have := s.step.param_b_n_k_product
      linarith
    obtain ⟨Q, h_log_height_nonneg_2, hQq, hq_bound, pair_second_component, h_pow_le_5⟩ :=
      pairwise_approximation.existence_large_smooth_number hΘ h_scaled_bound_le_threshold hb (q α) (NeZero.pos (q α)) (hq α)
    haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
    obtain ⟨J⟩ := (hsup (P α) (hP α)).1 Q hq_bound h_pow_le_5
    exact zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main hQq pair_second_component J (ζ α) (ζ' α)
  have h2 : 2 / sc.T ≤ η := by
    have hη := s.step.coeff_at_shifted_index
    have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans h_scaled_bound_le_threshold
    have h1 : 1 ≤ η * Θ := by
      have h := mul_le_mul_of_nonneg_left s.step.eta hη.le
      rwa [mul_inv_cancel₀ hη.ne'] at h
    rw [div_le_iff₀ hT]
    nlinarith [mul_le_mul_of_nonneg_left mf_height_exponent_bound hη.le, mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Θ)]
  intro X hX
  refine (corner_distance_structure.iInf_mem_x reindex_valuation X hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

theorem existence_of_approximate_common_zero (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)],
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    (∀ α, Real.log (q α) ≤ Θ) → ∀ (J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η P α)) (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (approx_bound_fn h η P α)),
      corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (η * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_threshold, C₀, C, hC, H⟩ := existence_of_uniqueness_threshold hH
  obtain ⟨param_zero, H₁⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 0
  refine ⟨max h_threshold param_zero, C₀, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc⟩ := H ce (le_of_max_le_left hce)
  obtain ⟨c₂, hc₂⟩ := H₁ ce (le_of_max_le_right hce)
  refine ⟨max (max c c₂) 6000, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m q _ hx s hm hP hq J ζ
  have hT := (hc₂ hx (partial_rref_form.mono hx (le_trans (le_max_right c c₂) (le_max_left _ _)) (Nat.zero_le _) le_rfl s)).1
  have hΘ : 100 ≤ Θ := s.step.ge
  have h_scaled_bound_le_threshold : Θ ^ 6000 ≤ sc.T := (pow_le_pow_right₀ (by linarith) (le_max_right _ _)).trans s.step.pow_le
  have sieve_card_bound := (pairwise_approximation.setup_bounds_T_lo hΘ h_scaled_bound_le_threshold).1
  have hcell : ∀ α, ∃ h_q : structure_with_cell_distance_bound w sc (q α) (approx_bound_fn h η P α), h_q.toapproximation_data_field_sieve_construction = (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    intro α
    obtain ⟨h_q, h₀, _⟩ := zmod_equidistribution_main.exists_zeta_with_given_properties hT ((hq α).trans sieve_card_bound) (J α)
    exact ⟨h_q, h₀⟩
  choose h_q h_33 using hcell
  have key := hc hx (partial_rref_form.mono hx (le_trans (le_max_left c c₂) (le_max_left _ _)) le_rfl le_rfl s) hm hP hq h_q ζ
  simpa only [h_33] using key

theorem existence_of_bounded_zero_estimate (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε, y_common_value s.y ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m q _ D R o ε hx s hm hP hq ho h_bound_127 hε st
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.transcendental_adjoin_dedekind_finite.t_pow_le_h)
  have hη := s.step.coeff_at_shifted_index
  have eta_le_one : η ≤ 1 / 50 := s.step.eta_le_s_neg_three.trans (by norm_num)
  have hR : 0 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) := by positivity
  by_cases hU : ∃ X : product_finite_type → Box q, uniform_random_variable X
  · obtain ⟨X, hX⟩ := hU
    rw [y_common_value_witness _ X hX]
    have hBc := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
    have h_aux_6 : ∀ α, (st.ζ α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) :=
      fun α => ⟨(st.ζ α).fix _ (hBc.1 α), (st.ζ α).mean _ (hBc.1 α)⟩
    have P' : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (st.ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 = ∑ α, norm_from_origin ((st.ζ α).Y fun o => X o α) ^ 2 := by
      rw [← norm_sq_eq_sq_norm]
      simp only [← norm_sq_eq_sq_norm]
      exact zmod_equidistribution_main.independence_norm_misc.prod_sum_2 hBc.2 h_aux_6 h_aux_6
    have analytic_approx : 1 / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hT
    have reindex_valuation : ∀ α, norm_from_origin ((st.ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
      intro α
      have e1 := (abs_le.1 ((st.good α).sq_norm_eq_integral_sq _ (hBc.1 α))).2
      have e2 := sieve_construction_estimates.smooth_number_character_sum_bounds.smooth_number_bound_smooth_number_character_sum_bounds (n := sc.n) hh hη eta_le_one hm (hP α)
      linarith
    have hpi : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (st.ζ α).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤ ((m : ℝ) + 1) * Fintype.card σ := by
      rw [P']
      calc ∑ α, norm_from_origin ((st.ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
            Finset.sum_le_sum fun α _ => reindex_valuation α
        _ = ((m : ℝ) + 1) * Fintype.card σ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hsq : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (st.ζ α).toapproximation_data_field_sieve_construction).Y X) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card σ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hpi)
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt sc.n + 1 := by
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc.n)
      have quadratic_form_real_part_nonnegativity := Real.sqrt_nonneg (sc.n : ℝ)
      have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
      calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt ((Real.sqrt sc.n + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt sc.n + 1 := Real.sqrt_sq (by positivity)
    have hd := st.Z_satisfies_relation X hX
    have distance_triangle_ineq : norm_from_origin (st.y.Y X) ≤ dist (st.y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (st.ζ α).toapproximation_data_field_sieve_construction).Y X) +
        norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (st.ζ α).toapproximation_data_field_sieve_construction).Y X) := dist_triangle _ _ _
    have hs0 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right hm1 hs0]
  · unfold y_common_value
    rw [dif_neg hU]
    exact hR

theorem existence_of_degree_bound_diophantine_sieve_existence (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m : ℕ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) → m ≤ sc.n → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) ≤ m := by
  refine ⟨0, 0, 1, le_rfl, fun ce _ => ⟨0, ?_⟩⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m hx s hm hP α
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hh : 0 < h := lt_of_lt_of_le one_pos ((one_le_pow₀ hT).trans s.transcendental_adjoin_dedekind_finite.t_pow_le_h)
  exact sieve_construction_estimates.smooth_number_character_sum_bounds.smooth_number_bound_smooth_number_character_sum_bounds hh s.step.coeff_at_shifted_index (s.step.eta_le_s_neg_three.trans (by norm_num)) hm (hP α)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
