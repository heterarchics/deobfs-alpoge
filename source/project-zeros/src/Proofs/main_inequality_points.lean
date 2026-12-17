module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.energy_bound_induction
public import Proofs.sieve_lower_bound_characters
public import Proofs.mma_sieve_inequality
public import Proofs.sieve_discriminant_bound
public import Proofs.lattice_point_inequality
public import Proofs.lower_bound_k_points
public import Proofs.entropy_support_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem main_inequality_single_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) →
      (∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := weighted_indicator_approximation.main_sieve_estimate_sieve_lower_bounds_and_characters hS (c₁ + 1)
  obtain ⟨tower_height_base, hB⟩ := weighted_indicator_approximation.main_inequality_k_points hS (c₁ + 1)
  obtain ⟨int_to_complex_embedding_multivariate_system_framework, one_point_weighted_sum_probabilistic_independence_bounds⟩ := weighted_indicator_approximation.main_lower_bound_k_points hS c₁
  refine ⟨max cH (max tower_height_base int_to_complex_embedding_multivariate_system_framework), ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J k ν hν hk h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2 hΛ Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 hDz
  have h_card_mul_le : cH ≤ c := (le_max_left _ _).trans hc
  have h_nonvanishing_5 : tower_height_base ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_intro_13 : int_to_complex_embedding_multivariate_system_framework ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_det_norm_lower_bound : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact one_point_weighted_sum_probabilistic_independence_bounds c h_intro_13 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J ν hν hk h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2
      hΛ h_det_norm_lower_bound Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 hDz
  push_neg at h_det_norm_lower_bound
  obtain ⟨B', hB'⟩ := security_energy_estimates.existence_of_compatible_box Q Z h_mem_z
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.prime_norm_leq_threshold]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans quadratic_fourier_bound.2.2.2.1
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with r_def
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have prop_preserved_equiv : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have valuation_compat : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have sigma_ge_one : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_product_nonneg_5 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have exp_nilpotent_intertiner : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_sigma_diff_supported : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_sigma_diff_supported (by positivity)
    have h_implication : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    have h_pow_le_pow_36 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have field_descent_to_valuation : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr iterated_tower_bounds_2
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_card_bound_25 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_card_bound_25
  have h_ratio_nonneg : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                     linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_ratio_nonneg (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have moller_column_decomposition : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have modular_difference_expression_derivative : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_poly_expr : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction, z := fun u => matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)),
      R := fun _ => R, int := fun _ => matrix_step_filtration_foundations.trunc_satisfies_bound R _ }
  have h1 := hH c h_card_mul_le w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J ν hν hk h_length_bound_2 diff_helper σ' hσ1
    h_lo_bound_2 w_2 hΛ R hR1 prop_preserved_equiv valuation_compat B' Z hB' s h_exp_bound_35 h_sum_bound_5 D₁ h_valuation_bound_6 (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c h_nonvanishing_5 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_m_le_theta h_qp_pair J ν hν hk h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2 R
    hR1 prop_preserved_equiv valuation_compat B' Z hB' e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D D₁ h_valuation_bound_6 h_valuation_bound_6 hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem main_inequality_finite_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = foldr_update v →
      dist (D.z (Fin.last k)) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) ≤ e₀ →
      k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st + lo * sum_up e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := weighted_indicator_approximation.mma_main_inequality hS (c₁ + 1)
  obtain ⟨tower_height_base, hB⟩ := weighted_indicator_approximation.main_inequality_k_plus_one_finite_point hS (c₁ + 1)
  obtain ⟨int_to_complex_embedding_multivariate_system_framework, one_point_weighted_sum_probabilistic_independence_bounds⟩ := weighted_indicator_approximation.main_lower_bound_k_plus_one_finite_point hS c₁
  refine ⟨max cH (max tower_height_base int_to_complex_embedding_multivariate_system_framework), ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J k ν hν hk h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2 hΛ Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D h_valuation_bound_6 hDz h_12 intro_hyp
  have h_card_mul_le : cH ≤ c := (le_max_left _ _).trans hc
  have h_nonvanishing_5 : tower_height_base ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_intro_13 : int_to_complex_embedding_multivariate_system_framework ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_det_norm_lower_bound : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact one_point_weighted_sum_probabilistic_independence_bounds c h_intro_13 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J ν hν hk diff_helper σ' hσ1 h_lo_bound_2 w_2
      hΛ h_det_norm_lower_bound Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D h_valuation_bound_6 hDz h_12 intro_hyp
  push_neg at h_det_norm_lower_bound
  obtain ⟨B', hB'⟩ := security_energy_estimates.existence_of_compatible_box Q Z h_mem_z
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.prime_norm_leq_threshold]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans quadratic_fourier_bound.2.2.2.1
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with r_def
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have prop_preserved_equiv : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have valuation_compat : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have sigma_ge_one : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_product_nonneg_5 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have exp_nilpotent_intertiner : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_sigma_diff_supported : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_sigma_diff_supported (by positivity)
    have h_implication : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    have h_pow_le_pow_36 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have field_descent_to_valuation : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr iterated_tower_bounds_2
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_card_bound_25 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_card_bound_25
  have h_ratio_nonneg : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                     linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_ratio_nonneg (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have moller_column_decomposition : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have modular_difference_expression_derivative : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_poly_expr : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1) :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction,
      z := fun u => matrix_step_filtration_foundations.trunc_id_of_bounded R (Fin.lastCases (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) ⊞₂ lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B')) (fun u' => σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u') N).Y (shifted_pair B' Z)) u),
      R := fun _ => R, int := fun _ => matrix_step_filtration_foundations.trunc_satisfies_bound R _ }
  have coordinate_satisfies_H : ∀ u : Fin k, D₁.z u.castSucc = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) ⊞₂ lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_card_mul_le w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J ν hν hk h_length_bound_2 diff_helper σ' hσ1
    h_lo_bound_2 w_2 hΛ R hR1 prop_preserved_equiv valuation_compat B' Z hB' s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D₁ h_valuation_bound_6 (fun _ => rfl) coordinate_satisfies_H h_12 hz2
  have h2 := hB c h_nonvanishing_5 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_m_le_theta h_qp_pair J ν hν hk diff_helper σ' hσ1 h_lo_bound_2 w_2 R
    hR1 prop_preserved_equiv valuation_compat B' Z hB' e₀ he₀ s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D D₁ h_valuation_bound_6 h_valuation_bound_6 h_12 h_12 hDz intro_hyp (fun _ => rfl) coordinate_satisfies_H hz2
  linarith


theorem main_inequality_infinite_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ≤ e₀ →
      k * σ' * sum_st_diagonal sc.n st + hi * sum_lo_plus_inr e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := weighted_indicator_approximation.main_lower_bound_sieve_lower_bounds_and_characters hS (c₁ + 1)
  obtain ⟨tower_height_base, hB⟩ := weighted_indicator_approximation.main_inequality_k_plus_one_infinite_point hS (c₁ + 1)
  obtain ⟨int_to_complex_embedding_multivariate_system_framework, one_point_weighted_sum_probabilistic_independence_bounds⟩ := weighted_indicator_approximation.main_lower_bound_k_plus_one_infinite_point hS c₁
  refine ⟨max cH (max tower_height_base int_to_complex_embedding_multivariate_system_framework), ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J k ν hν hk h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2 hΛ Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 hDz h_12 intro_hyp
  have h_card_mul_le : cH ≤ c := (le_max_left _ _).trans hc
  have h_nonvanishing_5 : tower_height_base ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_intro_13 : int_to_complex_embedding_multivariate_system_framework ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_det_norm_lower_bound : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact one_point_weighted_sum_probabilistic_independence_bounds c h_intro_13 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J ν hν hk diff_helper σ' hσ1 h_lo_bound_2 w_2
      hΛ h_det_norm_lower_bound Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 hDz h_12 intro_hyp
  push_neg at h_det_norm_lower_bound
  obtain ⟨B', hB'⟩ := security_energy_estimates.existence_of_compatible_box Q Z h_mem_z
  have iterated_tower_bounds_2 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.prime_norm_leq_threshold]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans quadratic_fourier_bound.2.2.2.1
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with r_def
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have prop_preserved_equiv : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have valuation_compat : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have sigma_ge_one : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_product_nonneg_5 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have exp_nilpotent_intertiner : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_sigma_diff_supported : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_sigma_diff_supported (by positivity)
    have h_implication : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    have h_pow_le_pow_36 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have field_descent_to_valuation : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr iterated_tower_bounds_2
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_card_bound_25 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_card_bound_25
  have h_ratio_nonneg : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                     linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_ratio_nonneg (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have moller_column_decomposition : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have modular_difference_expression_derivative : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_poly_expr : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1) :=
    { g := D.g, det := D.det, reduced_matrix_construction := D.reduced_matrix_construction,
      z := fun u => matrix_step_filtration_foundations.trunc_id_of_bounded R (Fin.lastCases (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) (fun u' => σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u') N).Y (shifted_pair B' Z)) u),
      R := fun _ => R, int := fun _ => matrix_step_filtration_foundations.trunc_satisfies_bound R _ }
  have coordinate_satisfies_H : ∀ u : Fin k, D₁.z u.castSucc = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_card_mul_le w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J ν hν hk h_length_bound_2 diff_helper σ' hσ1
    h_lo_bound_2 w_2 hΛ R hR1 prop_preserved_equiv valuation_compat B' Z hB' s h_exp_bound_35 h_sum_bound_5 D₁ h_valuation_bound_6 (fun _ => rfl) coordinate_satisfies_H h_12 hz2
  have h2 := hB c h_nonvanishing_5 w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_m_le_theta h_qp_pair J ν hν hk diff_helper σ' hσ1 h_lo_bound_2 w_2 R
    hR1 prop_preserved_equiv valuation_compat B' Z hB' e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D D₁ h_valuation_bound_6 h_valuation_bound_6 h_12 h_12 hDz intro_hyp (fun _ => rfl) coordinate_satisfies_H hz2
  linarith


end spectral_character_approximation.global_zeta_properties
