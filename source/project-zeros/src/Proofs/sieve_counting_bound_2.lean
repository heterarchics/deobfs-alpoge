module

public import Proofs.sieve_integral_inequality
public import Proofs.approximation_transfer_bound
public import Proofs.convolution_shift_approx
public import Proofs.log_card_box_bounds
public import Proofs.box_component_ineq
public import Proofs.matrix_null_vector_bounds
public import Proofs.sieve_constant_bounds
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_counting_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding

set_option maxHeartbeats 800000 in
open Classical in
theorem main_counting_bound_sieve_counting_bound (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (δ : ℝ), 0 ≤ δ →
      (∀ u, dist (D.z u) (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ δ) →
      sc.ω.weight_exception_sum_bound ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun v => (ν v : ZMod P)) ∧ (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
        ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P ν v) = w.A.field_map P (D.z v)) →
          k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st - 2 * Fintype.card Pl -
              (k * (δ + σ' * (sc.T ^ c₁)⁻¹) * √(sum_st_diagonal sc.n st + Fintype.card σ) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                  (sc.T ^ c₁)⁻¹)))) ≤
            inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P ν)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
              (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))) := by
  obtain ⟨supported_by_K_only, hL⟩ := convolution_shift_approximation.main_approximation_existence_convolution_shift_approximation hS c₁
  obtain ⟨cN, hN⟩ := log_sum_and_norm_bounds.main_combined_bounds_log_sum_and_norm_bounds hS c₁
  refine ⟨supported_by_K_only + cN + 20, ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton lo hi hsupp hhi hlh
    J k ν h_neq_filter h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 h_log_bound_113 B' Z h_omega_bound_2 s h_exp_bound_35 h_sum_bound_5 D δ hδ hD
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_ideal_gen_prop := sc.t_upper_bound
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  have epsilon_minus_one_mem : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have hR' := parameter_constraints_main
  unfold main_hypothesis_bundle_main_sieve_estimate integral_section_main at hR'
  obtain ⟨⟨-, -⟩, -, -, h_bound_122, -, -, -, -, h_bound_plus_kappa⟩ := hR'
  have beta_ne_zero := g.beta_pos_x
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have one_le_exp_beta : 1 < g.β := by linarith
  have h_sc_lower_bound : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have k_le_t_2 : (k : ℝ) ≤ sc.T := h_length_bound_2.trans h_sc_lower_bound
  have h_card_le_injective : (Fintype.card σ : ℝ) ≤ sc.T := h_set_eq_singleton.card_le.trans h_sc_lower_bound
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_sigma_exists : (0 : ℝ) ≤ σ' := σ'.2
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_le_one : (1 : ℝ) ≤ lo := le_trans h_sigma_fst h_lo_bound_2
  have h_ratio_nonneg : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : 0 ≤ X := mul_nonneg (mul_nonneg h_sigma_exists (by linarith)) valuation_subring_integral.le
  have h_norm_le_t : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [h_ratio_quantity_eq]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h_sigma_fst, h_ideal_gen_prop, valuation_subring_integral]) valuation_subring_integral.le
    linarith only [this]
  have h_galois_commute : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) h_sigma_exists
    rw [h_ratio_quantity_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) valuation_subring_integral.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [h_norm_le_t, analytic_approx]
  have h_x_cubed_le : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_norm_le_t 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul h_galois_commute h1 (by positivity) h_log_height_nonneg_4
      _ = X ^ 3 := by ring
  have one_le_h := h_set_eq_singleton.H_at_least_one
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.h_lambda_positive
  have log_ratio_nonneg : 0 ≤ Real.log (2 * H) / sc.ω.Λ := div_nonneg h_log_nonneg_59 hΛ.le
  have hdiff : ∀ a b : ℤ, (|a| : ℝ) ≤ H → (|b| : ℝ) ≤ H → a ≠ b →
      sc.ω.weight_exception_sum_bound (Real.log (2 * H) / sc.ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ (a - b) := by
    intro a b ha hb hab
    have kernel_nonzero_2 : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (additive_combinatorics_sieve.matrix_null_vector_bounds.nondivisibility_ae sc.ω kernel_nonzero_2) ?_ (fun P _ h => h)
    have h1 : (0 : ℝ) < |((a - b : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast kernel_nonzero_2)
    have h2 : |((a - b : ℤ) : ℝ)| ≤ 2 * H := by
      push_cast
      calc |(a : ℝ) - b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hΛ.le
  have hM2 := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2)
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun i P => ¬ ((P : ℕ) : ℤ) ∣ (ν i.1 - ν i.2))
    fun i hi => hdiff _ _ (diff_helper _) (diff_helper _) fun h => (Finset.mem_filter.1 hi).2 (h_neq_filter h)
  have hM3 := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.univ : Finset (Fin k))
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun u P => ¬ ((P : ℕ) : ℤ) ∣ (s - ν u))
    fun u _ => hdiff _ _ h_exp_bound_35 (diff_helper u) (h_sum_bound_5 u)
  have hM1 := hL c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J ν h_length_bound_2 diff_helper s h_exp_bound_35 B' Z h_omega_bound_2
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hM1 hM2) hM3) ?_ ?_
  · rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2).card : ℝ) ≤ (k : ℝ) * k := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun i => i.1 ≠ i.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have e1 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ =
        ((k : ℝ) + 1) ^ 2 * (Real.log (2 * H) / sc.ω.Λ) := by ring
    rw [e1]
    nlinarith only [mul_le_mul_of_nonneg_right hcard log_ratio_nonneg, mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) log_ratio_nonneg]
  rintro P h_weighted_homog_sum ⟨⟨almost_every, hs1⟩, pfaffian_as_determinant_of_submatrix⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinj : Function.Injective fun u => ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u v huv
    by_contra kernel_nonzero_2
    exact hs1 (v, u) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => kernel_nonzero_2 h.symm⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 huv)
  refine ⟨hinj, fun v h => pfaffian_as_determinant_of_submatrix v (Finset.mem_univ v) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h), ?_⟩
  intro z hz
  have evals_vanish : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have h_exists_bounded : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have h_j_bound_2 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.lambda_le_Y_squared
    nlinarith only [h1, h2, h3, h4, h_log_bound_113, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map
  have g_nonzero_tau := sc.tau_positive_2
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.chain_edge_lengths_positive
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le valuation_subring_integral.le
    have h_coeff_eq_5 : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith [sc.linear_log_cubic_bound]
    exact sc.tau_le_bound_2.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have eval_sum_result := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 evals_vanish _
    have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have zero_character_bounded_denominator : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left zero_character_bounded_denominator hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction (X := fun α o => zmod_shift_add (B' o) (Z o) α) hUX hm
  have span_eps_eq_span_h : valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) := by
    refine ⟨trunc_error_bound, fun α => (sorted_enumeration_tail α).trans ?_⟩
    have zero_character_bounded_denominator : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ zero_character_bounded_denominator]
    exact hle α
  obtain ⟨hx, -, hy⟩ := almost_every h_card_bound_8 E span_eps_eq_span_h
  have hst : ∀ α, decreasing_truncated_sequence_prop sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := h_set_eq_singleton.iterative_join α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans h_set_eq_singleton.depth hj)⟩
  have h_s1_ne_zero : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ kernel_nonzero_2
    obtain ⟨i, -, hi'⟩ := h_set_eq_singleton.supp α j μ kernel_nonzero_2
    simp only [Parameters.pairing_map, Set.mem_Ioc] at hi'
    have exp_nilpotent_intertiner : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner beta_ne_zero.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ kernel_nonzero_2).2]⟩
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_r_bound_le_qy : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h_theta : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have norm_eq_self_2 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.log_bound_34, h_r_bound_le_qy, quadratic_form_real_part_nonnegativity]
  have h_hi_le_g_beta_t_sq : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right k_le_t_2 h_sigma_exists
    linarith only [this, h_card_bound_25]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine h_j_bound_2 _ (mul_nonneg (by positivity) h_ratio_nonneg) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [norm_eq_self_2, quadratic_form_real_part_nonnegativity]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 h_hi_le_g_beta_t_sq h_ratio_nonneg (mul_nonneg (by positivity) (by linarith))
    have eval_rename_sum_inr_eq_aeval_map : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have bounded_rational_projection_from_linear_map : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h5, h_x_cubed_le, hT]
  have h_bound_12 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, transition_matrix_existence, mul_nonneg (sq_nonneg (sc.n : ℝ)) transition_matrix_existence]
    have h2 := mul_le_mul_of_nonneg_right h1 h_ratio_nonneg
    linarith
  have hsq : sum_st_diagonal sc.n st ≤ Fintype.card σ * m :=
    log_sum_and_norm_bounds.entropy_bound_by_card_times_m h_set_eq_singleton.iterative_join h_set_eq_singleton.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have h_applied_8 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast h_set_eq_singleton.depth) norm_eq_self_2
  have h_sum_bound_24 : sum_st_diagonal sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul h_card_le_injective h_applied_8 (Nat.cast_nonneg _) valuation_subring_integral.le
    nlinarith only [this, hsq]
  have h_log_eq : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_set_eq_singleton.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [h_card_le_injective, valuation_subring_integral, hT]
  have haN : √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_sum_bound_24, h_log_eq, h_card_le_injective, analytic_approx])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) ≤
      √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    rcases isEmpty_or_nonempty σ with h_sigma_6 | h_sigma_6
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (shifted_pair B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z) = 0 := by
        show (matrix_word_data.preimage_2 (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map
            (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u))).Y (shifted_pair B' Z) ⊞₂
            (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (shifted_pair B' Z o).1) = 0
        rw [h1, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right]
        show approximation_data_field_sieve_construction.max_of_equivariance_maps _ _ = 0
        simp [approximation_data_field_sieve_construction.max_of_equivariance_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_from_origin]
    · have h := (hN c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J (ν u) (diff_helper u) B' Z h_omega_bound_2).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_y_pow_ne_zero : norm_from_origin (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))) ≤
      √(sum_st_diagonal sc.n st + Fintype.card σ) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    rcases isEmpty_or_nonempty σ with h_sigma_6 | h_sigma_6
    · have h0 : (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)) = 0 := by
        show approximation_data_field_sieve_construction.max_of_equivariance_maps _ _ = 0
        simp [approximation_data_field_sieve_construction.max_of_equivariance_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_from_origin]
    · have h := (hN c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J s h_exp_bound_35 B' Z h_omega_bound_2).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hsize : 8 * √(sc.n : ℝ) * (k * (σ' * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) +
      2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹))) ≤ (P : ℕ) := by
    have valuation_bound_submodule_2 : 0 ≤ √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) hε0
    refine h_j_bound_2 _ (mul_nonneg (by positivity) (mul_nonneg transition_matrix_existence (mul_nonneg h_sigma_exists valuation_bound_submodule_2))) ?_
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [norm_eq_self_2, analytic_approx])
        _ = sc.T := Real.sqrt_sq valuation_subring_integral.le
    have choice_2_aI1_n1_le_k0_2T : (σ' : ℝ) * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹) ≤ σ' * (4 * sc.T) := mul_le_mul_of_nonneg_left (by linarith) h_sigma_exists
    have choice_a_n1_bound := mul_le_mul k_le_t_2 choice_2_aI1_n1_le_k0_2T (mul_nonneg h_sigma_exists valuation_bound_submodule_2) valuation_subring_integral.le
    have card_le_two_pow_T := mul_le_mul (show 8 * √(sc.n : ℝ) ≤ 8 * sc.T by linarith) choice_a_n1_bound
      (mul_nonneg transition_matrix_existence (mul_nonneg h_sigma_exists valuation_bound_submodule_2)) (by linarith)
    have eval_rename_sum_inr_eq_aeval_map : 8 * sc.T * (sc.T * (σ' * (4 * sc.T))) = 32 * (σ' * sc.T ^ 3) := by ring
    have bounded_rational_projection_from_linear_map : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T ^ 2 * (σ' * sc.T ^ 3) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 3 := mul_nonneg h_sigma_exists (pow_nonneg valuation_subring_integral.le 3)
    have reduction_coordinate_height_dichotomy : 100 * (σ' * sc.T ^ 3) ≤ sc.T ^ 2 * (σ' * sc.T ^ 3) := mul_le_mul_of_nonneg_right (by nlinarith only [hT]) h5
    nlinarith only [card_le_two_pow_T, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h5, reduction_coordinate_height_dichotomy, h_x_cubed_le]
  have hzr : ∀ u, dist (w.A.field_map P (D.z u))
      (σ' • w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) ≤ δ := by
    intro u
    rw [← matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul]
    exact (w.dist_nonexpanding_under P _ _).trans (hD u)
  have key := spectral_character_approximation.box_component_bounds.spectral_bound_with_error_terms w e st sc.n hst h_set_eq_singleton.span_abbrev h_set_eq_singleton.le_one hsupp h_lo_le_one hlh hhi h_s1_ne_zero P h_card_bound_8 h_bound_12
    E trunc_error_bound ν hinj σ' h_lo_bound_2
    (fun u => w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)))
    (t := (sc.T ^ c₁)⁻¹) (δ₁ := δ)
    (variance_bound_structured_weight_definitions := √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ)) hε0 hx hnx s
    (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))) hy
    (fun u => w.A.field_map P (D.z u)) hzr hp hsize z hz
  refine le_trans ?_ key
  have hc0 : (0 : ℝ) ≤ k * (δ + σ' * (sc.T ^ c₁)⁻¹) :=
    mul_nonneg transition_matrix_existence (add_nonneg hδ (mul_nonneg h_sigma_exists hε0))
  have t1 := mul_le_mul_of_nonneg_left h_y_pow_ne_zero hc0
  linarith

end spectral_character_approximation.global_zeta_properties.sieve_counting_bound
