module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_approximation_bound_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_coefficient_and_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private def scale_parameter_cubed (sc : sieve_parameter_context) (h_ideal_gen_prop : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.log_bound_34]
  sc_T_lower_bound := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  t_upper_bound := h_ideal_gen_prop
  chain_edge_lengths_positive := mul_pos sc.chain_edge_lengths_positive (by have := sc.sc_T_lower_bound; positivity)
  linear_log_cubic_bound := by
    have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := by
    have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.tau_le_bound_2
  scale_bound := by
    have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound, sc.sc_T_lower_bound]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive
      nlinarith [sc.chain_edge_lengths_positive]
    exact le_trans (pow_le_pow_left₀ (div_nonneg h_min_spec (mul_pos sc.chain_edge_lengths_positive (by positivity)).le) hd 20) sc.scale_bound

private theorem Y_determines_output {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc sc' : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc' q a) (h : J'.Y = J.Y) :
    J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
  congr 1

private theorem level_shift (sc sc' : sieve_parameter_context) (h : sc'.T = sc.T ^ 3) : zmod_equidistribution_main.sieve_decay_power sc' 5 = zmod_equidistribution_main.sieve_decay_power sc 4 := by
  have valuation_subring_integral : 0 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]
  norm_num

theorem main_distance_bound_theorem (hH : uniform_nonempty_property) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N), uniform_random_variable (shifted_pair B X) →
      dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
        ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := main_approximation_bound_sieve_constructions_3 hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound h_intro_43 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ pair_second_component J B X hBX
  obtain ⟨⟨he, term_dkpmwk⟩, hK, k_eta_bound_2, h_bound_122, term_rcuemq, h_beta_lattice, hlo, volume_real_thin_eq, hY⟩ := hE.beta_T_bounds
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_bound_122
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have t_pow_le_truncation : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ analytic_approx hk
  have h_all_e_in_k2 : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (t_pow_le_truncation k hk))
  have h_poly_ineq_5 : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have h_pow_bound_40 : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ one_le_exp_beta (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (h_poly_ineq_5 _ h_product_ge_one c₁ (by omega))
  have h_ideal_gen_prop : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ valuation_subring_integral.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ h_product_ge_one (by omega : 3 ≤ c)).trans hE.lambda_at_least_100)
  have h_e_sq_le_iterate : sc.e ≤ (sc.T ^ 5)⁻¹ := h_all_e_in_k2 5 (by omega)
  set sc' := scale_parameter_cubed sc h_ideal_gen_prop h_e_sq_le_iterate with injection_witness
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have coroot_commutes_with_other_e : sc'.e = sc.e * sc.T ^ 2 := rfl
  have h_ramification_tower : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := h_all_e_in_k2 (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have h_p_adic_data : filter_condition_structure c₁ sc' g := by
    refine ⟨⟨⟨?_, term_dkpmwk⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact h_ramification_tower c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ analytic_approx (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact k_eta_bound_2.trans (le_self_pow₀ analytic_approx (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (h_poly_ineq_5 _ analytic_approx c₁ (by omega)).trans h_bound_122
    · exact h_pow_bound_40.trans term_rcuemq
    · exact h_pow_bound_40.trans h_beta_lattice
    · show sc.ω.frame_prop_condition ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (h_poly_ineq_5 _ analytic_approx c₁ (by omega))
      nlinarith
    · exact h_pow_bound_40.trans hE.lambda_at_least_100
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith [sc.t_upper_bound]
      exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega : c₁ ≤ c)).trans hE.scale_bound
    · obtain ⟨h1, h2, h3⟩ := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ analytic_approx (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow valuation_subring_integral.le (le_self_pow₀ analytic_approx (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h_ramification_tower 20 (by omega)
  have h_size_param_class : lifting_structure_weighted_triple_approximation C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound := by
    refine { h_intro_43 with constant_poly_size_bound := ?_, theta_power_le_threshold := ?_, n_at_least_eight := ?_ }
    · exact le_trans (by exact_mod_cast hC) h_intro_43.constant_poly_size_bound
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [h_intro_43.hundred_le_Theta]
      exact ((pow_le_pow_right₀ h_defect_lower_bound (by omega : c₁ ≤ c)).trans h_intro_43.theta_power_le_threshold).trans (le_self_pow₀ analytic_approx (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := h_intro_43.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := h_poly_ineq_5 _ analytic_approx c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) h_intro_43.n_at_least_eight
  have hQ' : ∀ i, pairwise_ord_bounded * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show pairwise_ord_bounded * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 pairwise_ord_bounded with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (h_poly_ineq_5 _ analytic_approx c₁ (by omega)) h0).trans (hQ i)
    · have : pairwise_ord_bounded * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have log_q_bound_6 : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow valuation_subring_integral.le (le_self_pow₀ analytic_approx (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [pair_second_component i]
  have left_kernel_of_one_minus_eps : ∀ α : is_norm_on_R2 κ m, ∃ J' : w.field_sieve_data sc' (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), J'.Y = (J α).Y := by
    intro α
    refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ analytic_approx (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.chain_edge_lengths_positive.le (one_le_pow₀ analytic_approx)
  choose J' hJ' using left_kernel_of_one_minus_eps
  have weighted_monomial_function : (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) = (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) :=
    funext fun α => Y_determines_output (J α) (J' α) (hJ' α)
  have key := hS w sc' g h_p_adic_data ε Θ r κ m N ϖ i₀ kl uniform_zero_bound h_size_param_class 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q hQ' log_q_bound_6 J' B X hBX
  rw [weighted_monomial_function, level_shift sc sc' hT'] at key
  rw [dist_comm]
  exact key

end spectral_character_approximation.Filter.filter_coefficient_and_approximation
