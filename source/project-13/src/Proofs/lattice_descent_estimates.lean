import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity
import Proofs.opaque_prop_instance
import Proofs.reduced_hypothesis_main
import Proofs.axiom_conjunction_holds

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

theorem theorem_main_estimates_and_descent : prop_i_sieve_bilinear_intersection_axioms := by
  intro h_intro_45 h_weight_bound_4 bilinear_axioms h_intro_context h_dep_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.lift_mu_nonneg
  have h_sieve_inequality := hK.s_bound_le_mu
  have h_sqrt_nonneg_2 : 0 ≤ K.S.sqrt_eight_lambda_eta := Real.sqrt_nonneg _
  have transpose_bound := hK.measurable_matrix_transpose_bound_by_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.hundred_times_pow_Q_le_pow_Q (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.q_pow_ge_one 59
    push_cast at h₁
    linarith
  have sieve_card_bound : (c : ℝ) * K.μ + c' * K.μ + K.S.sieve_constant < K.S.card := by
    refine hK.x_lt_card ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.sieve_constant ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have h_sum_bound_15 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num))
  have ideal_restriction_norm_bound := (h_dep_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') h_sum_bound_15)
  have low_bound_apply := (h_dep_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) h_sum_bound_15)
  have hπ := hK.normalized_squared_norm.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.circuit_decomposition_def Z w d x f j m →
      K.S.multiplicative_homomorphism_structure Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (h_intro_45 K.S).mono hx.2 le_rfl fun P hP hR => (bilinear_axioms K.S P Z w d x f _ hP hR).of_target x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := h_intro_context K.S Z w a b y y' e e' _ _ _ hF ideal_restriction_norm_bound low_bound_apply (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') sieve_card_bound
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (h_weight_bound_4 K.S a b).2.2⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

private theorem zero_is_triple {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) : twisted_all_steps_in_complement Z Z 0 := by
  simp [twisted_all_steps_in_complement, probabilistic_independence_bounds.probability_x]

private theorem loc_preserved_under_phi {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function)
    (morphism_evaluation_at_points : ∀ α, probabilistic_independence_bounds.Loc (Z α)) (β : τ) : probabilistic_independence_bounds.Loc (canonical_choice φ Z β) :=
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp fun v => φ v β

theorem alias_main_estimates_and_descent_3 : prop_j_sieve_bilinear_intersection_axioms := by
  intro X _ _ _ σ _ Z pt morphism_evaluation_at_points
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_25, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      h_axioms_conj, h_theta_transform,
    -, -, -, -, -⟩ := E.ultrafilter_data.opaque_prop_structure_instance.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact zero_is_triple Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : twisted_all_steps_in_complement (transformed_process g (transformed_process g' Z)) (transformed_process g (canonical_choice φ' Z)) p' :=
        h_extra_25 _ _ _ g (fun α => (morphism_evaluation_at_points α).loc_rename g') (loc_preserved_under_phi φ' Z morphism_evaluation_at_points) hg'
      have h2 : twisted_all_steps_in_complement (canonical_choice φ' (transformed_process g Z)) (canonical_choice φ' (canonical_choice φ Z)) p :=
        h_covariance (transformed_process g Z) (canonical_choice φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_theta_transform _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ nonvanishing_specialization_derivation_wronskian_galois_invarian ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • nonvanishing_specialization_derivation_wronskian_galois_invarian) nonvanishing_specialization_derivation_wronskian_galois_invarian ≤ dist (g • nonvanishing_specialization_derivation_wronskian_galois_invarian) (g • pt) + (dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist nonvanishing_specialization_derivation_wronskian_galois_invarian pt + (dist (g • pt) pt + dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt nonvanishing_specialization_derivation_wronskian_galois_invarian := by rw [dist_comm nonvanishing_specialization_derivation_wronskian_galois_invarian pt]; linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)

namespace sqrt_product_mu_bounds

variable {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n}

theorem sqrt_product_upper_bound (hK : K.parameter_bounds_structure) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.scaled_lambda 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.scaled_lambda 60 / 3 := by
  obtain ⟨h_int_approx_bound, -⟩ := hK.nodes
  obtain ⟨h_ratio_2, h_psi_prop_3, -, h_factorization⟩ := hK.card_is_finite
  have hQ := hK.q_at_least_100
  have h_q_pow_le_j_sq := hK.q_pow_pos 60
  have q_pow_le_k : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast h_int_approx_bound
  have from_membership : (1 : ℝ) ≤ K.k := (hK.q_pow_ge_one 122).trans q_pow_le_k
  have he := hK.w_pos 60
  have h_delta_bound_2 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.scaled_lambda 60 ^ 2 := by
    have reduction_coordinate_height_dichotomy := Real.sq_sqrt h_delta_bound_2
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
    have is_homogeneous : K.lam = (K.Q : ℝ) ^ 60 * K.scaled_lambda 60 := by
      rw [hK.pow_Q_shift (a := 60) (i := 0) (j := 60) rfl, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda]
    have hnk := hK.n_kappa_le_Q_lam_sq
    rw [is_homogeneous] at hnk
    have pow_expansion : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have card_lower_bound_2 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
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

theorem S_le_mu1 (hK : K.parameter_bounds_structure) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, h_ceil_bound_4, -, -, -, -, -, h_prod_le_j⟩ := hK.nodes
  have k_rho_bound : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast h_ceil_bound_4
  push_cast at k_rho_bound
  have hη := K.S.h_eta_pos_3
  have eta_le_one_2 := hK.eta_le_one
  have hD := hK.D0_pos
  have scaled_result := hK.low.2.2.1
  have h_sieve_inequality := hK.sieve_constant.2.2
  have h_common_denom : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.hundred_times_pow_Q_le_pow_Q (i := 0) (j := 20) (by norm_num)
  have h_delta_bound_2 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.lift_mu_nonneg
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_ratio_2, h_psi_prop_3, -⟩ := hK.card_is_finite
      exact_mod_cast le_trans h_psi_prop_3 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) h_ratio_2)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have rho_d_nonneg : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right h_common_denom (mul_nonneg h_delta_bound_2 hD.le)).trans h_sieve_inequality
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

end sqrt_product_mu_bounds

open sqrt_product_mu_bounds in
theorem group_action_extension_main_result : prop_l_group_action_extension := by
  intro density_zero_filter _ sieve_swap_invariance fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc kernel_nonzero zero_set_degree_bound_degree_bounds_and_linear_dependence hinj h_factorial_bound y_exists
    hrep hframe alg_hom_result
  obtain ⟨hfin, almost_every, h_d_eq_eval⟩ := y_exists
  obtain ⟨h_int_approx_bound, h_ceil_bound_4, h_degree_eq, h_above_cond, -, hk_node_component, h_node_component, h_prod_le_j⟩ := hK.nodes
  have from_membership : 1 ≤ K.k := le_trans (hK.q_pow_ge_one_nat 122) h_int_approx_bound
  have h_fixed_point : ∀ v, A.D (g v • y) = A.D y := fun v => A.degree_invariant_under_torsor (g v) hfin
  obtain ⟨C⟩ := K.S.f_is_additive.def_X.sieve_bilinear_field K.k K.ρ₀ K.k N (fun v => g v • y) hinj h_factorial_bound from_membership
    fun v => ⟨hfin.map_scalar_mult (g v), asymptotic_bounds_and_scaling.group_action_preserves_predicate almost_every (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [h_fixed_point]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have left_kernel_of_one_minus_eps := hK.J_at_least_1
  have h_eventually_2 := hK.D0_pos
  have scaled_result := hK.low.2.2.1
  have rho_cont_diff : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.rho_ge_one
  have k_rho_bound : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast h_ceil_bound_4
  have h_nonneg_product_4 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have h_bound_pow_le : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left h_d_eq_eval (Nat.cast_nonneg _)).trans h_degree_eq
  have k_le_j : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨h_ratio_2, h_psi_prop_3, -⟩ := hK.card_is_finite
      exact_mod_cast le_trans h_psi_prop_3 (le_trans (Nat.le_mul_of_pos_left _ (hK.q_pow_ge_one_nat 45)) h_ratio_2)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.f_is_additive.def_X.height C s hsN
    refine ⟨hf, hl.mono (h_ceil_bound_4.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * log_house s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ h_nonneg_product_4 k_rho_bound 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * complexity_bound_constant A.F ≤ 2 * K.ρ * K.J := by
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
    have cubic_diophantine_bound_for_helper_fn : K.S.almost_every_def ((1 : ℕ) * K.μ) fun P => polynomial_vanishes_on_weight_matrix P w' ∧ ∀ v, K.S.approximation_property_sieve_approximation_properties_3 P Z
        (extend_weight_by_correction (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.computable_with_exp_bound)) w') a (g v • y) (K.scaled_lambda 60)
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
    have top_val_eq : ∑ _β : Unit, (top_val n K.S.κ (fun j => a (α, j)) - top_val n K.S.κ fun j => a (γ, j)) ≤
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.probabilistic_independence_bounds
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process)

namespace bilinear_extension_sum_injection_lemmas

private theorem norm_scaled_by_sqrt_two {A : masking_structure} {n : ℕ} (S : algebraic_cocycle_data A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    weighted_distance S (sum_type_weight a a) 0 = √2 * weighted_distance S a 0 := by
  unfold weighted_distance atom_collection
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sum_type_weight, inner_product_of_up_maps_formula]
  ring

end bilinear_extension_sum_injection_lemmas

theorem prop_n_main_result : prop_n_doubling_approximation_via_group_element := by
  intro embedding_bounds_implies_sieve_2 transfer approx_implies_alias implication_chain_four key_implies_structure_holds A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c morphism_evaluation_at_points hy hc
  obtain ⟨good_seq_witness, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_indep_transform, h_axiom_component, -, -, -, axiom_holds, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  choose I hI using morphism_evaluation_at_points.1
  obtain ⟨V, I', hdisj, hV⟩ := h_indep_transform (Finset.univ.biUnion I) z
  have h_trans_basis : realizes_L (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_axiom_component Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      morphism_evaluation_at_points (fun _ => le_rfl) (by simp [probability_x])
    simpa using h
  have h_reflect_subset : ∀ β, Loc (V β) := fun β => h_trans_basis.1 (.inr β)
  obtain ⟨g, hoff⟩ := axiom_holds Z V 0 morphism_evaluation_at_points.1 h_reflect_subset (by rw [hV.2]; exact morphism_evaluation_at_points.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_div_le_self : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.q_lower_bound]) (by norm_num)
    omega
  have f_is_additive := key_implies_structure_holds K hK
  have h_good_seq_witness : K.good_sequence_condition_witness_weighted_valuation c (g • y) := (f_is_additive.mv g y good_seq_witness.1).2.2.1 c good_seq_witness
  have ht := transfer K.S y (g • y) (f_is_additive.low c y good_seq_witness hQ) (f_is_additive.low c (g • y) h_good_seq_witness hQ)
  refine ⟨g, V, h_trans_basis, ⟨?_, ?_⟩, bilinear_extension_sum_injection_lemmas.norm_scaled_by_sqrt_two K.S a⟩
  · have h := f_is_additive.box c c y (g • y) good_seq_witness h_good_seq_witness (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (embedding_bounds_implies_sieve_2 K.S).mono ((embedding_bounds_implies_sieve_2 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.s_bound_le_mu, hK.lift_mu_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.approximation_property_sieve_approximation_properties_3 P V w a (g • y) e (i * K.π) := by
        simpa using (approx_implies_alias K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 morphism_evaluation_at_points.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := implication_chain_four K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.sqrt_eight_lambda_eta hP morphism_evaluation_at_points.1 h_reflect_subset hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.measurable_matrix_transpose_bound_by_one])⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι]
  {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exists_index_for_beta_false (hR : decomposition_structure_properties K dep τ) (β : partition_block dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), threshold_count K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1 ∧
      pair_def K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.partition_block.fst_2 β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ideal_span_implies_ker_membership (G.partition_block.fst_2 β)).2.1
  unfold threshold_count at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Fintype ι] in
private theorem expand_sum_formula (u : ℤ) (β : partition_block dep) {i : Fin (K.Q ^ 13 + 1)}
    (h_r_le_r_prime : threshold_count K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1) (hb : pair_def K dep τ (β, false) = .inl (β, i))
    (w : connected_decomposition_group_action K dep → ℤ) :
    polynomial_evaluation_map_main_estimates_and_descent K dep τ u w (pair_def K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (index_split_def K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, polynomial_evaluation_map_main_estimates_and_descent, h_r_le_r_prime, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [index_split_def, Nat.sub_zero]

section filtration_truncation
variable [DecidableEq ι]

private theorem inl_case_identity (y : ι → K.C → ℤ) (v : connected_decomposition_group_action K dep × K.C → ℤ) (x : index_pair_type_sieve_bilinear_intersection_axioms K dep)
    (c : K.C) :
    lifted_integer_map K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [lifted_integer_map, add_boundary_correction]

private theorem inr_false_case_recursion (y : ι → K.C → ℤ) (v : connected_decomposition_group_action K dep × K.C → ℤ)
    (β : partition_block dep) (c : K.C) :
    lifted_integer_map K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.partition_block.fst_2 β) c * v (.inr (β, true), ∅) := by
  simp [lifted_integer_map, add_boundary_correction]

private theorem inr_true_case_identity (y : ι → K.C → ℤ) (v : connected_decomposition_group_action K dep × K.C → ℤ)
    (β : partition_block dep) (c : K.C) :
    lifted_integer_map K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [lifted_integer_map, add_boundary_correction]

private theorem commute_map_composition (hR : decomposition_structure_properties K dep τ) (z : ι → K.C → ℤ)
    (v : connected_decomposition_group_action K dep × K.C → ℤ) :
    build_index_map K dep τ z v ∘ Prod.map (pair_def K dep τ) id =
      lift_z_with_pair K dep z (v ∘ Prod.map (pair_def K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, build_index_map, lift_z_with_pair, add_boundary_correction, hR.fin3_embedding_injective.eq_iff]
  rfl

private theorem weighted_commutation_identity (hR : decomposition_structure_properties K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : connected_decomposition_group_action K dep × K.C → ℤ) :
    compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ u) (lifted_integer_map K dep y v) ∘ Prod.map (pair_def K dep τ) id =
      lift_z_with_pair K dep (fun l I => y l I * u ^ threshold_count K τ l)
        (compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ u) v ∘ Prod.map (pair_def K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_for_beta_false hR β
    have hsum : ∀ β' : partition_block dep, ((β', false) : is_norm_on_R2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, compose_phi_with_projection, lift_z_with_pair, add_boundary_correction, hsum]
    rw [expand_sum_formula u β h_r_le_r_prime hb, expand_sum_formula u β h_r_le_r_prime hb]
    simp only [index_split_def, inl_case_identity, inr_false_case_recursion, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, h_r_le_r_prime]
    simp only [pair_def, polynomial_evaluation_map_main_estimates_and_descent]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, compose_phi_with_projection, lift_z_with_pair, add_boundary_correction, pair_def, polynomial_evaluation_map_main_estimates_and_descent, inr_true_case_identity]
    simp

end filtration_truncation

private theorem linear_decomposition_exists (hR : decomposition_structure_properties K dep τ) (u : ℤ) (β : partition_block dep) :
    ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, polynomial_evaluation_map_main_estimates_and_descent K dep τ u v (pair_def K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.fst_2 β) * v (.inr (β, false)) := by
  obtain ⟨i, h_r_le_r_prime, hb⟩ := exists_index_for_beta_false hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [expand_sum_formula u β h_r_le_r_prime hb, h_r_le_r_prime]
  rfl

theorem implies_filtration_step_properties_implies_weight_compatibility_properties : implication_a_weight_compatibility := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : decomposition_structure_properties K dep τ := hR K dep τ hN hS
  exact ⟨commute_map_composition h, fun y v x c => inl_case_identity y v x c, weighted_commutation_identity h,
    linear_decomposition_exists h⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
