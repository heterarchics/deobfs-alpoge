module

public import Proofs.zmod_tuple_bijections
public import Proofs.product_metric_correlation_bound
public import Proofs.eigenvalue_window_sieve
public import Proofs.modular_decay_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.decoupling_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_decoupling_bound (hH : uniform_nonempty_property) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N), uniform_random_variable (shifted_pair B X) →
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B o) (X o)))
        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, mono_bound_result⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ h_log_eq J B X hU
  have hε := hS.ε_pos
  have h_main_result_2 : (10 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨q₀, h_q0, h_q0_prime_bound, h_q_prime_2⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.epsilon_upper_bound_one_over_hundred]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have graded_ring_prop : ∀ α : is_norm_on_R2 κ m, spectral_character_approximation.smooth_number_approximation.diophantine_approximation_triple cF sc g q₀ (i₀ - kl) (kl + uniform_zero_bound) m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) N :=
    fun α => spectral_character_approximation.diophantine_approximation_2.main_diophantine_approximation_bound_diophantine_approximation_5 hE hS hC (by omega) h_q0 h_q0_prime_bound h_q_prime_2 α
  have h_t_upper : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_upper
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_continuous_3 : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have h_sc_lower_bound : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans h_t_upper (le_self_pow₀ analytic_approx (by norm_num)))
    rw [h1]; nlinarith [pow_pos valuation_subring_integral 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.epsilon_upper_bound_one_over_hundred]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
    have h4 := hS.n_at_least_eight
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_upper
    have reduction_coordinate_height_dichotomy : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
    linarith
  have half_n_le_bound : (N : ℝ) / 2 ≤ pairwise_ord_bounded := by
    obtain ⟨omega_singleton⟩ : Nonempty product_finite_type := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.kappa_threshold]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : is_norm_on_R2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X omega_singleton).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have complex_sign_to_zmod2 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := h_lifted_eval_bound (e, fun _ => 0) α₁
    have h2 := h_lifted_eval_bound (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [lifted_eval, ZMod.val_zero, complex_sign_to_zmod2] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : is_norm_on_R2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have h_sign_map : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ pairwise_ord_bounded * sc.T ^ c := by
        apply mul_le_mul half_n_le_bound (h_sc_lower_bound.trans h_continuous_3) (by positivity) (by linarith)
  have log_p_le_bound : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_log_eq i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_morphism_eval_4 : ∀ α (B₀ : product_finite_type → ZMod (Q α.2)) (X₀ : product_finite_type → ZMod N), uniform_random_variable (shifted_pair B₀ X₀) →
      inner_product_form ((J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (shift_label B₀ (lift_vec_to_O X₀))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, h_continuous_on_2, hp, mem_iunion_witness, h_lift_mem_span, exp_nilpotent_intertiner, hmn, hst, padic_val_bound, hon, hsupp, h_rat_between, -⟩ := graded_ring_prop α
    exact mono_bound_result w sc g hR h_continuous_on_2 q₀ hp mem_iunion_witness (i₀ - kl) (kl + uniform_zero_bound) h_lift_mem_span exp_nilpotent_intertiner (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) m hmn hst padic_val_bound hon
      hsupp N h_rat_between (Q α.2) (h_sign_map α.2) (log_p_le_bound α.2) (J α) B₀ X₀ hu
  have h_inner_prod_zero_3 := spectral_character_approximation.diophantine_approximation_2.correlation_bound_sum_over_sigma w (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_morphism_eval_4
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : is_norm_on_R2 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => shift_by_integer_modulus 1 (B o) (X o) := by
    funext ω α
    simp [shift_by_integer_modulus, lifted_eval]
  rw [hV] at h_inner_prod_zero_3
  have hΘ := hS.hundred_le_Theta
  have h_le_submodule : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.theta_power_le_threshold
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have reduction_coordinate_height_dichotomy : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := h_inner_prod_zero_3
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right h_le_submodule (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end spectral_character_approximation.Filter.decoupling_bounds
