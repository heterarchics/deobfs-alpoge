import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

theorem first : implication_approximation_to_step := by
  intro hW K W N _ _ _ _ _ Z morphism_evaluation_at_points A hA η hη
  have : Module.Finite K W := morphism_evaluation_at_points.fin
  obtain ⟨C, valuation_compat_4, hC⟩ := hW K W N Z morphism_evaluation_at_points (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := Nat.cast_nonneg _
  have scaled_measure_nonneg : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ rank_in_subset A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [rank_in_subset]; linarith
  have h_rank_strict_increase : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ rank_in_subset A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [rank_in_subset]; linarith
  have finrank_monotone : ∀ A' A'' : Submodule K W, rank_in_subset A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [rank_in_subset]; linarith
  have h_rank_zero : ∀ A' : Submodule K W, rank_in_subset A' A' = 0 := by intro A'; simp [rank_in_subset]
  have h_digit_weighted_2 : ∀ A' : Submodule K W, sup_value Z 0 A' A' = 0 := by intro A'; simp [sup_value]
  have as_sup : ∀ A' A'' : Submodule K W,
      sup_value Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [sup_value, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have moller_character_formula : 0 ≤ d := by have := morphism_evaluation_at_points.pos A; linarith
  have val_le_from_approximation : ∀ A'', sup_value Z 0 A A'' ≤ d := by
    intro A''; rw [as_sup]; have := morphism_evaluation_at_points.pos A''; linarith
  set S : Set ℝ := (fun A'' => sup_value Z 0 A A'' / rank_in_subset A A'') '' {A'' | A < A''} with hS
  have vol_ne_top : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have nonempty_set : S.Nonempty := ⟨_, ⊤, vol_ne_top, rfl⟩
  have h_bdd_above : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', h_a_double_prime, rfl⟩
    have h1 := h_rank_strict_increase A A'' h_a_double_prime
    rw [div_le_iff₀ (by linarith)]
    have := val_le_from_approximation A''
    nlinarith
  set μs := sSup S with hμs
  have h_mu_nonneg : 0 ≤ μs := by
    have h1 : sup_value Z 0 A ⊤ / rank_in_subset A ⊤ ∈ S := ⟨⊤, vol_ne_top, rfl⟩
    have h2 := le_csSup h_bdd_above h1
    have h3 : 0 ≤ sup_value Z 0 A ⊤ / rank_in_subset A ⊤ := by
      apply div_nonneg
      · rw [as_sup]; exact moller_character_formula
      · exact scaled_measure_nonneg A ⊤ le_top
    linarith
  have cubic_diophantine_bound_for_helper_fn : ∀ A'', A ≤ A'' → sup_value Z 0 A A'' ≤ μs * rank_in_subset A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_digit_weighted_2, h_rank_zero]; simp
    · have h1 : sup_value Z 0 A A'' / rank_in_subset A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup h_bdd_above h1
      have h3 := h_rank_strict_increase A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with eta_bound
  have hc_le_n : 0 ≤ C * n ^ 4 := by positivity
  have h_eta_pos_2 : 0 < η' := by
    simp only [eta_bound, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have h_eta_bound_6 : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have h_eta_le_r_div_eight : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have eta_scaled_bound : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have eta_le_eta_prime : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup nonempty_set (show μs - η' < μs by linarith)
  have hr1 := h_rank_strict_increase A A₁ hA₁
  set μ := sup_value Z 0 A A₁ / rank_in_subset A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have h_digit_weighted_eq : sup_value Z 0 A A₁ = μ * rank_in_subset A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have mu_upper_bound : μ ≤ μs := by
    have := cubic_diophantine_bound_for_helper_fn A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, h_digit_weighted_eq, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := cubic_diophantine_bound_for_helper_fn A'' h
    have h2 := scaled_measure_nonneg A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_digit_weighted_2, h_rank_zero]; simp
    · have h_a_double_prime : A ≤ A'' := le_trans hA₁.le h
      have h1 := cubic_diophantine_bound_for_helper_fn A'' h_a_double_prime
      have h2 : sup_value Z 0 A₁ A'' = sup_value Z 0 A A'' - sup_value Z 0 A A₁ := by
        rw [as_sup, as_sup, as_sup]; ring
      have h3 : rank_in_subset A₁ A'' = rank_in_subset A A'' - rank_in_subset A A₁ := by simp only [rank_in_subset]; ring
      have h4 := h_rank_strict_increase A₁ A'' h'
      have h5 := finrank_monotone A A₁
      rw [h2, h_digit_weighted_eq]
      have reduction_coordinate_height_dichotomy : (μs - μ) * rank_in_subset A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) h_eta_pos_2.le
      have h7 : (η - η') * 1 ≤ (η - η') * rank_in_subset A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have z_sub_x_ne_zero : (η - η') * rank_in_subset A₁ A'' ≤ (μ + η - μs) * rank_in_subset A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h_sub_ne_zero : μs * rank_in_subset A A'' = μs * rank_in_subset A₁ A'' + μs * rank_in_subset A A₁ := by rw [h3]; ring
      nlinarith
  · have h_intro_var3 : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        rank_in_subset A A₁ * sup_value Z 0 A A'' ≤ rank_in_subset A A'' * sup_value Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := cubic_diophantine_bound_for_helper_fn A'' h1
      have g2 := scaled_measure_nonneg A A'' h1
      have galois_factor_multiplicative := finrank_monotone A A''
      have analytic_zeta_polynomial_dependence_result := finrank_monotone A A₁
      have integer_null_vector_existence_result : rank_in_subset A A₁ * sup_value Z 0 A A'' ≤ rank_in_subset A A₁ * (μs * rank_in_subset A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have auxiliary_lie_divisor_coefficient_bound : μs * rank_in_subset A A₁ ≤ sup_value Z 0 A A₁ + η' * rank_in_subset A A₁ := by
        rw [h_digit_weighted_eq]; nlinarith
      have main_hypotheses_implication_lie_lattice_entry_bounds : rank_in_subset A A'' * (μs * rank_in_subset A A₁) ≤ rank_in_subset A A'' * (sup_value Z 0 A A₁ + η' * rank_in_subset A A₁) :=
        mul_le_mul_of_nonneg_left auxiliary_lie_divisor_coefficient_bound g2
      have secondary_hypotheses_implication : rank_in_subset A A'' * rank_in_subset A A₁ ≤ n * n :=
        mul_le_mul galois_factor_multiplicative analytic_zeta_polynomial_dependence_result (by linarith) quadratic_form_real_part_nonnegativity
      have esymm_small_valuation_identity_gaussian_sum_period_domain : η' * (rank_in_subset A A'' * rank_in_subset A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left secondary_hypotheses_implication h_eta_pos_2.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (finrank_monotone A A₁) h_intro_var3
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ h_eta_pos_2.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
