import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.reduced_hypothesis_main

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)

namespace group_action_extension_of_approximation_sieve_bilinear_intersection_axioms

variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n}

theorem sqrt_product_upper_bound (hK : K.parameter_constraints_scaled_element_existence) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.scaled_lambda 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.scaled_lambda 60 / 3 := by
  obtain ⟨h_int_approx_bound, -⟩ := hK.nodes
  obtain ⟨h_ratio_2, h_psi_prop_4, -, h_factorization_4⟩ := hK.card_fin_m_fintype
  have hQ := hK.q_at_least_100
  have h_q_pow_le_j_sq := hK.q_pow_pos 60
  have q_pow_le_k : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast h_int_approx_bound
  have from_membership : (1 : ℝ) ≤ K.k := (hK.q_pow_ge_one 122).trans q_pow_le_k
  have he := hK.w_pos 60
  have h_delta_bound_3 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.scaled_lambda 60 ^ 2 := by
    have reduction_coordinate_height_dichotomy := Real.sq_sqrt h_delta_bound_3
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.h_eta_pos_3
  have eta_le_one_2 := hK.eta_le_one
  have h_k_le_card : 0 ≤ K.k * K.scaled_lambda 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨h_k_le_card, ?_⟩, Real.sqrt_le_iff.2 ⟨h_k_le_card, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.scaled_lambda 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have is_homogeneous_2 : K.lam = (K.Q : ℝ) ^ 60 * K.scaled_lambda 60 := by
      rw [hK.w_power_shift (a := 60) (i := 0) (j := 60) rfl, growth_data_sorting_network_permutation_bounds.parameter_constraints_scaled_element_existence.zero_index_equals_lambda]
    have hnk := hK.n_kappa_le_Q_lam_sq
    rw [is_homogeneous_2] at hnk
    have pow_expansion : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have card_lower_bound_3 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have implies_euclidean_plane : 0 ≤ ((K.Q : ℝ) ^ 60 * K.scaled_lambda 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.scaled_lambda 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.scaled_lambda 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.scaled_lambda 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.scaled_lambda 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.scaled_lambda 60 ^ 2 := by rw [pow_expansion]
        _ ≤ K.k * K.scaled_lambda 60 ^ 2 := by gcongr
    have transition_matrix_existence : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.scaled_lambda 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.scaled_lambda 60 / 3) ^ 2 := by ring

theorem S_le_mu1 (hK : K.parameter_constraints_scaled_element_existence) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, h_ceil_bound_5, -, -, -, -, -, h_prod_le_j⟩ := hK.nodes
  have k_rho_bound : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast h_ceil_bound_5
  push_cast at k_rho_bound
  have hη := K.S.h_eta_pos_3
  have eta_le_one_2 := hK.eta_le_one
  have hD := hK.D0_pos
  have scaled_result := hK.low.2.2.1
  have h_sieve_inequality := hK.sieve_constant.2.2
  have h_common_denom : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 20) (by norm_num)
  have h_delta_bound_3 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_ratio_2, h_psi_prop_4, -⟩ := hK.card_fin_m_fintype
      exact_mod_cast le_trans h_psi_prop_4 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) h_ratio_2)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have rho_d_nonneg : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right h_common_denom (mul_nonneg h_delta_bound_3 hD.le)).trans h_sieve_inequality
  have h_eta_mu_bound : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ eta_le_one_2
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have left_kernel_of_one_minus_eps := hK.j_positive
      nlinarith
    nlinarith
  linarith

end group_action_extension_of_approximation_sieve_bilinear_intersection_axioms

open group_action_extension_of_approximation_sieve_bilinear_intersection_axioms in
theorem group_action_extension_main_result : prop_l_group_action_extension := by
  intro density_zero_filter _ sieve_swap_invariance fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc kernel_nonzero zero_set_degree_bound_degree_bounds_and_linear_dependence hinj h_factorial_bound y_exists
    hrep hframe alg_hom_result
  obtain ⟨hfin, almost_every, h_d_eq_eval⟩ := y_exists
  obtain ⟨h_int_approx_bound, h_ceil_bound_5, h_degree_eq_4, h_above_cond, -, hk_node_component, h_node_component, h_prod_le_j⟩ := hK.nodes
  have from_membership : 1 ≤ K.k := le_trans (hK.q_pow_ge_one_nat 122) h_int_approx_bound
  have h_fixed_point : ∀ v, A.D (g v • y) = A.D y := fun v => A.degree_invariant_under_torsor (g v) hfin
  obtain ⟨C⟩ := K.S.f_prime_additive.base_structure_exists.sieve_bilinear_field K.k K.ρ₀ K.k N (fun v => g v • y) hinj h_factorial_bound from_membership
    fun v => ⟨hfin.map_submodule_by_linear (g v), asymptotic_bounds_and_scaling.group_action_preserves_bounded almost_every (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [h_fixed_point]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have left_kernel_of_one_minus_eps := hK.j_at_least_one
  have h_eventually_4 := hK.D0_pos
  have scaled_result := hK.low.2.2.1
  have rho_cont_diff : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.rho_ge_one
  have k_rho_bound : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast h_ceil_bound_5
  have h_nonneg_product_4 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have h_bound_pow_le : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left h_d_eq_eval (Nat.cast_nonneg _)).trans h_degree_eq_4
  have k_le_j : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_ratio_2, h_psi_prop_4, -⟩ := hK.card_fin_m_fintype
      exact_mod_cast le_trans h_psi_prop_4 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) h_ratio_2)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.f_prime_additive.base_structure_exists.height C s hsN
    refine ⟨hf, hl.mono (h_ceil_bound_5.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * log_house s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ h_nonneg_product_4 k_rho_bound 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * degree_dependent_constant A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have h_min_le_left : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have j_squared_eq_neg_one : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right h_min_le_left j_squared_eq_neg_one]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (rho_cont_diff.trans h_min_le_left) j_squared_eq_neg_one]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have cubic_diophantine_bound_for_helper_fn : K.S.weight_exception_sum_bound ((1 : ℕ) * K.μ) fun P => cone_relation P w' ∧ ∀ v, K.S.ratfunc_eval_and_deriv_pair P Z
        (modified_weights (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) w') a (g v • y) (K.scaled_lambda 60)
          ((99 : ℕ) * K.π) :=
      (density_zero_filter K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (sieve_swap_invariance K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (alg_hom_result v).1 (alg_hom_result v).2⟩
    have inj_on_pt : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h kernel_nonzero
      · exact absurd h.symm kernel_nonzero
      · rfl
    have top_val_eq : ∑ _β : Unit, (lift_sum_formula n K.S.κ (fun j => a (α, j)) - lift_sum_formula n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (bounded_height_framework.E.implication_chain_framework.reduced_hypothesis_set_holds.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.kappa_nonneg zero_set_degree_bound_degree_bounds_and_linear_dependence).2
    have hX : ∑ v, A.D (g v • y) + error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : log_house s + K.k + 1 ≤ 5 * K.J := by linarith
    have eventually_nhdd := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.scaled_lambda 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) inj_on_pt (fun _ => zero_set_degree_bound_degree_bounds_and_linear_dependence) top_val_eq hsN h_above_cond hX hT
      cubic_diophantine_bound_for_helper_fn
    obtain ⟨hη₁, hη₂⟩ := sqrt_product_upper_bound hK
    have hm := S_le_mu1 hK
    refine (density_zero_filter K.S).mono eventually_nhdd ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.scaled_lambda 60 := mul_nonneg (Nat.cast_nonneg _) (hK.w_pos 60).le
      linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
