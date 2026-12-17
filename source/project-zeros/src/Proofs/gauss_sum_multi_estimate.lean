module
public import Proofs.spectral_frame_parameters
public import Proofs.product_metric_distance
public import Proofs.triple_polynomial_bound
public import Proofs.approximate_linear_combination
public import Proofs.good_exponent_existence
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem multi_dimensional_estimate (hH : uniform_nonempty_property) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ),
    approx_condition_D c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.consistent_weighting (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (X : ∀ α, product_finite_type → ZMod (q α)), uniform_random_variable (fun ω α => X α ω) →
      w.approximation_sequence (w.multi_sieve_apply J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, h_card_mul_le⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨h_ramification_tower, -⟩, hW⟩ := hM.beta_T_bounds
  have h_height_bound_6 : (100 : ℝ) ≤ S := hM.h_z_lower_bound.trans hM.kappa_z_bound
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_u_pos : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.s_bound_t
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hW
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h3
  have h_one_le_product_5 : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le one_le_exp_beta hS1
  have analytic_section_result : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) analytic_section_result _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have h_tau : integral_section_main (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.lower_monotone_in_level, hM.exp_neg_keta_le_three_pow.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, reduction_coordinate_height_dichotomy,
      fun P hP => ?_, z_sub_x_ne_zero⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_u_pos _) hSc
    gcongr
  have hW' : integral_section_main cH sc g S := integral_section_main.property_downward_in_c h_tau hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P hP).2
  have h_lambda_nonneg_2 : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le one_le_exp_beta) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_one_le_product_5 (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_34 := hM.log_bound_34.trans hM.kappa_z_bound, sc_T_lower_bound := h_height_bound_6,
      t_upper_bound := le_rfl, chain_edge_lengths_positive := inv_pos.2 hS0, linear_log_cubic_bound := (one_div S).ge, tau_positive_2 := by positivity,
      tau_le_bound_2 := le_rfl, scale_bound := h_lambda_nonneg_2 }
  have field_setup_inst : integral_section_main cH sc' g sc'.T := hW'
  have height_product_bound_height_invariance_and_dependence : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ h_one_le_product_5 (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have exp_nilpotent_intertiner : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp zero_character_bounded_denominator).1 ((hlq α).trans hM.kappa_z_bound)
  have K : ∀ α, w.approximation_structure_field_sieve_construction sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (h_card_mul_le w sc' g field_setup_inst (a α) (q α) (J α).iterative_join (ha α) (J α).le_one (height_product_bound_height_invariance_and_dependence α) (exp_nilpotent_intertiner α))
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one (by linarith)]; exact analytic_approx)
  have sorted_enumeration_tail : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := h_ramification_tower
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_u_pos _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (h_u_pos _) (pow_le_pow_right₀ hS1 (by omega))
  have e_le_tau_pow : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := sorted_enumeration_tail
  have h_le_inv_sq : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact sorted_enumeration_tail.trans (inv_anti₀ (h_u_pos _) (pow_le_pow_right₀ hS1 (by omega)))
  have h_inverse_bound_3 : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have h_e1_nonneg : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (h_u_pos _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.s_bound_t.trans sc.t_upper_bound)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ one_le_exp_beta (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_one_le_product_5 (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.threshold_bound_5
  have proper_analytic_action_4 : ∀ α, uniform_random_variable (X α) := independent_projection_additive_combinatorics_sieve hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    product_metric_distance_bounds.dist_bound_six_e1 w (J α) (K α) (proper_analytic_action_4 α) e_le_tau_pow hR hB h_e1_nonneg h_le_inv_sq h_inverse_bound_3 (h_inverse_bound_3.trans (by norm_num))
  obtain ⟨N, card_def_x⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [card_def_x]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [card_def_x]; push_cast; linarith
  obtain ⟨h_integrally_closed, term_odirzr, struct_factor_bound_def⟩ := product_metric_distance_bounds.triple_bound_NA_Sc (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) h_height_bound_6 (one_le_pow₀ hS1) one_le_exp_beta hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have h_bound_expr_2 : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left term_odirzr (by positivity)).trans (struct_factor_bound_def.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ one_le_exp_beta (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) (by rw [card_def_x, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (proper_analytic_action_4 α))
    (fun α _ => (K α).approx _ (proper_analytic_action_4 α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) h_e1_nonneg
    (h_inverse_bound_3.trans (by norm_num)) one_pos rfl h_bound_expr_2
  simp only [one_smul] at hA
  have h_build_mf_eq : w.multi_sieve_apply J X = span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (span_of_finset_pairwise Finset.univ fun α => (K α).Y (X α)) (w.multi_sieve_apply J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [h_build_mf_eq, dist_comm]
    refine (product_metric_distance_bounds.product_metric_dist_bound_crt_reconstruction_and_entropy _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine h_integrally_closed.trans (le_of_eq ?_)
    ring
  · refine term_odirzr.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have height_of_finite_family_nonneg : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (h_u_pos _)).le
    have term_nairsn : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_height_bound_6
    have main_implication : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have h_pow_le_pow_48 : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 h_e1_nonneg.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have log_bound_8 : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [main_implication]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right term_nairsn height_of_finite_family_nonneg
      linarith
    calc dist y (w.multi_sieve_apply J X) ≤ dist y (span_of_finset_pairwise Finset.univ fun α => (K α).Y (X α)) +
          dist (span_of_finset_pairwise Finset.univ fun α => (K α).Y (X α)) (w.multi_sieve_apply J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end spectral_character_approximation
