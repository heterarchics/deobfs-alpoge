module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_bound
public import Proofs.gaussian_factor_invariance
public import Proofs.divided_difference_bound
public import Proofs.cone_eval_mod_p
public import Proofs.monotone_approximability_radius
public import Proofs.three_branch_norm_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.three_branch_norm_bounds

theorem existence_of_good_c_for_sieve_step : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q q' : ℕ) [NeZero Q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q →
      Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_by_index g f r k α)) (multiplicative_map_structure : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_above_index g f r m α)),
      approximation_condition_sieve_approximation sc (sc.τ / sc.T) (construct_from_J1_J2 r k m J₁ multiplicative_map_structure q' ϖ R)
        (fun P E => build_W_prime_M_F_from_E sc.n ϖ m k g f P (restrict_fin_range k m E)) (20 * zmod_equidistribution_main.sieve_decay_power sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g sieve_card_bound h_beta_in_g eval2_homogeneous_scaling_compatible_embedding_lifting h_pow_le_17 Θ r m k hr main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep h_valuation_bound_14 hη ϖ i₀ hi₀ hϖ f bilinear_form_neg_left hft R hR1 valuation_compat
    Q q' _ _ hQ h_log_eq hq' J₁ multiplicative_map_structure
  let J : ∀ i α, w.field_sieve_data sc Q (three_branch_nnnorm_family g f r m k i α) :=
    @Fin.cons 2 (fun i => ∀ α, w.field_sieve_data sc Q (three_branch_nnnorm_family g f r m k i α)) multiplicative_map_structure (fun _ => J₁)
  have h_separation_2 : construct_from_J1_J2 r k m J₁ multiplicative_map_structure q' ϖ R = approximation_data_field_sieve_construction.smul 3 (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R fun i =>
      approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') (example_values i) 0
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 (J i)))) := by
    unfold construct_from_J1_J2 scaled_combination_filter
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h_separation_2]
  classical
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by norm_num, fun v => ?_⟩
    fin_cases v <;> simp
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_length_bound_2 : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := linear_bound_from_3000th_power hΘ h_scaled_bound_le_threshold
    norm_num
    linarith
  have log_height_upper_bound_height_bounds_and_monotonicity : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := linear_bound_from_3000th_power hΘ h_scaled_bound_le_threshold
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp; linarith
    · simp; linarith
  have htT : sc.T ≤ ϖ := by
    obtain ⟨-, -, hβ, -⟩ := sieve_card_bound.2
    have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.T ^ 3000 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4; positivity)
    have beta_ne_zero : 0 < g.β := g.beta_pos_x
    have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right beta_ne_zero.le he
    have lam_ge_hundred : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.sc_T_lower_bound]
    rw [hϖ]
    linarith [sc.sc_T_lower_bound]
  have g_le_t : (ϖ : ℝ) ≤ sc.G := by
    obtain ⟨-, exp_nilpotent_intertiner, hβ, -⟩ := sieve_card_bound.2
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.h_eta_pos_4.le)).trans exp_nilpotent_intertiner
    have beta_ne_zero : 0 < g.β := g.beta_pos_x
    have h_product_ge_one : 1 ≤ g.β * sc.T := by
      have : (1 : ℝ) ≤ sc.T ^ 3000 := one_le_pow₀ analytic_approx
      nlinarith
    have house_pow_le_pow_house : g.β * sc.T ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ h_product_ge_one (by norm_num)
    rw [hϖ]
    nlinarith
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := by
    have wronskian_valuation_bounds_2 : 1 ≤ sc.G := analytic_approx.trans sc.t_upper_bound
    exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)).trans h_pow_le_17
  have hnd : ∀ i (u : ℤ), example_values i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [example_values] at h <;> subst h <;> norm_num
  have hc : ∀ i, ((mk_renaming_perm (example_values i) : ℝ≥0) : ℝ) + r + ((0 : Fin 3 → ℝ≥0) i : ℝ≥0) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := linear_bound_from_3000th_power hΘ h_scaled_bound_le_threshold
    intro i
    have h_aeval_eq_submodule : ((mk_renaming_perm (example_values i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mk_renaming_perm, example_values] <;> norm_num
    simp only [Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith
  have hst : ∀ i α, decreasing_truncated_sequence_prop sc.n (three_branch_nnnorm_family g f r m k i α) := by
    intro i α
    rcases helper_is_zero_or_step_function g f r m k i α with h | h <;> rw [h]
    · exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    · exact step_function_bounded_three_branch_norm_bounds g f bilinear_form_neg_left
  have hg : ∀ i α j μ, three_branch_nnnorm_family g f r m k i α j μ ≤ 1 := by
    intro i α j μ
    rcases helper_is_zero_or_step_function g f r m k i α with h | h <;> rw [h]
    · simp
    · rw [step_function_eq_selector_apply]
      unfold truncation_cone_approximation.of_submodule
      split_ifs <;> simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h3 := linear_bound_from_3000th_power hΘ h_scaled_bound_le_threshold
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have nonvanishing_log_representation : ∀ (i : Fin 3) (α : Unit × Fin (r + 1)), Real.log (((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    intro i α
    have : 0 ≤ Real.log (q' : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    simp only
    linarith
  have h_quotient_prop : ∀ (i : Fin 3) (α β : Unit × Fin (r + 1)), 3 ^ r * (r + 1) * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) β : ℝ) *
      sc.T ^ 10 ≤ ((fun _ _ => Q) : Fin 3 → Unit × Fin (r + 1) → ℕ) i α := by
    intro i α β
    simp only
    calc (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (Q : ℝ) := hQ
  have hQ' : ∀ α : Unit × Fin (r + 1), 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ => q') : Unit × Fin (r + 1) → ℕ) α) :=
    fun _ => hq'
  have ho : ∀ i, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') (example_values i)
      ((0 : Fin 3 → ℝ≥0) i) (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) ((0 : Fin 3 → ℝ≥0) i) (J i)))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro i
    have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith [sc.sc_T_lower_bound]
    refine spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting (example_values i) (hnd i) _ _ (hc i) (J i)
      hQ' (fun _ => h_log_eq) hnm) ?_
    rw [le_div_iff₀ h_varpi_ne_zero]
    linarith [hR1]
  have S0 := sieve_equidistribution.main_equidistribution_bound_sieve_equidistribution (Φ := Unit) eval2_homogeneous_scaling_compatible_embedding_lifting fin3_embedding_injective (by norm_num) h_length_bound_2 existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity ϖ htT g_le_t R valuation_compat hΛ example_values
    hnd (fun i => mk_renaming_perm (example_values i)) 0 hc hst hg hnm nonvanishing_log_representation J h_quotient_prop hQ' ho
  have deficiency_eq_one : 1 < 3 * (ϖ : ℝ) := by linarith [sc.sc_T_lower_bound]
  have p_lt_p : ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) := by
    obtain ⟨-, exp_nilpotent_intertiner, hβ, hlo, -, h_remaining_9, volume_real_thin_eq, -⟩ := sieve_card_bound.2
    intro P hP
    have h_lo_le_p : sc.lo + 1 ≤ ((P : ℕ) : ℝ) := by
      have h := (volume_real_thin_eq P hP).1
      rw [h_remaining_9]
      exact_mod_cast h
    have hi : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right _ _).trans hi₀
    have he : Real.exp (i₀ * g.η) ≤ sc.T :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi g.h_eta_pos_4.le)).trans exp_nilpotent_intertiner
    have beta_ne_zero : 0 < g.β := g.beta_pos_x
    have implies_chain_step : sc.T ≤ sc.T ^ 3000 := le_self_pow₀ analytic_approx (by norm_num)
    have h_beta_lower : 100 ≤ g.β := by linarith [sc.sc_T_lower_bound]
    have beta_in_t : 100 * 100 ≤ g.β * sc.T := mul_le_mul h_beta_lower sc.sc_T_lower_bound (by norm_num) beta_ne_zero.le
    have h_bound_122 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) (by linarith)
    have h_norm_sq_bound_9 : 2 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ 3000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
    have last_arg : (r : ℝ) ≤ sc.T := by
      have : Θ ≤ Θ ^ 3000 := le_self_pow₀ h_defect_lower_bound (by norm_num)
      linarith
    have h4 : 4 * (ϖ : ℝ) ≤ 8 / 5 * (g.β * sc.T) := by
      rw [hϖ]
      have := mul_le_mul_of_nonneg_left he beta_ne_zero.le
      linarith
    refine ⟨?_, ?_⟩
    · have : (r : ℝ) < ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    · linarith
  have h_gamma_bound_3 : ∀ j μ, weighted_indicator_sum_sieve_approximation_2 g f j μ = truncation_cone_approximation.of_submodule (weighted_sum_over_partition g f) j μ := step_function_eq_selector_apply g f
  have h_bdd_support : ∀ P ∈ sc.ω.S, truncation_cone_approximation.bounded_support_function (P : ℕ) sc.n ϖ (weighted_sum_over_partition g f) := by
    intro P hP
    have complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.rational_linear_map_integrality.1 P
    refine ⟨?_, selector_bounded g f bilinear_form_neg_left, fun μ hμ => ?_, ?_⟩
    · classical
      unfold weighted_sum_over_partition
      refine Finset.measurable_sum _ fun i _ => ?_
      exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
    · by_cases h : ∃ i₀ < g.K, μ ∈ g.pairing_map i₀
      · obtain ⟨i₀, hi₀, hμ'⟩ := h
        rw [selector_at_matching_index g f hi₀ hμ']
        by_contra kernel_nonzero_2
        exact hμ ((hft i₀ kernel_nonzero_2).2 hμ')
      · simp only [not_exists, not_and] at h
        exact selector_outside_partition g f h
    · rw [complex_structure_sq]
      intro μ hμ
      exact ⟨by linarith [hμ.1], by linarith [hμ.2, (p_lt_p P hP).2]⟩
  have v_le_bound_expr : ∀ P ∈ sc.ω.S, ∀ E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      build_W_prime_M_F_from_E sc.n ϖ m k g f P (restrict_fin_range k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
        fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun i => option_int_type.mk_word (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
          (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P sc.n ![0, 1, 2] example_values ϖ (fun i => mk_renaming_perm (example_values i)) 0 (three_branch_nnnorm_family g f r m k) E)
          (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (1, 0))) :=
    fun P hP E hE => main_identity_three_branch main_conjunction_third_group_holds sc.n_at_least_one (by
      intro h0; rw [h0] at deficiency_eq_one; norm_num at deficiency_eq_one) P (sc.ω.prime_lower_bound_2 P hP) (p_lt_p P hP).1 (h_bdd_support P hP) h_gamma_bound_3 hst E hE
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 6 + 10 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 20 * zmod_equidistribution_main.sieve_decay_power sc 6 ∧
      3 * (zmod_equidistribution_main.sieve_decay_power sc 6 + 10 * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 20 * zmod_equidistribution_main.sieve_decay_power sc 6 := by
    have h3 := linear_bound_from_3000th_power hΘ h_scaled_bound_le_threshold
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have h5 := sequence_ratio_bound sc h2
    have reduction_coordinate_height_dichotomy : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
    constructor <;> linarith
  intro X hX
  have hM := S0 X hX
  unfold prime_weight_structure.weight_exception_sum_bound at hM ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans h_sum_bound_3.1)
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun fiber_weight_sum => hP.2 ?_⟩
    intro E hE apply_extension
    have h1 := fiber_weight_sum E hE apply_extension
    rw [v_le_bound_expr P hP.1 E hE]
    show dist (w.A.field_map P ((3 : ℝ≥0) • _)) _ ≤ _
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, (w.core P).nnonneg_smul, normed_smul_metric_space.dist_smul_nnreal]
    have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
    rw [h3]
    calc (3 : ℝ) * dist _ _ ≤ 3 * (zmod_equidistribution_main.sieve_decay_power sc 6 + 10 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
          gcongr
          exact h1
      _ ≤ 20 * zmod_equidistribution_main.sieve_decay_power sc 6 := h_sum_bound_3.2
  · intro P _ _
    exact sc.ω.nonneg P

end spectral_character_approximation.normalization_structure
