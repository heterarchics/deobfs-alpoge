module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.energy_bound_induction
public import Proofs.linear_form_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.linear_form_height_bounds

theorem main_lower_bound_k_points (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) →
      (∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨c₀, -, construction_bound⟩ := main_existence_threshold_linear_form_height_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J k ν hν hk
    h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2 hΛ h_det_norm_lower_bound Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 hDz
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, hε, hb, -⟩ := construction_bound c hc w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_qp_pair J σ' h_lo_bound_2 h_det_norm_lower_bound Z h_mem_z
  obtain ⟨hsq, main_theorem_assembly_3, -, -⟩ := zero_state_yields_zero_quantities e sc.n house_zero_eq_zero_house_function_and_theta_polynomials
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_ratio_nonneg : 0 ≤ hi := by linarith
  have epsilon_minus_one_mem : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm_from_origin (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, norm_from_origin (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_triangle_inequality_scaled (hDz u) (hε _ (diff_helper u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg h_ratio_nonneg (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := lower_bound_pairing D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inverse_power_simplify (by linarith) c₁) epsilon_minus_one_mem (hε s h_exp_bound_35)
    (hb s h_exp_bound_35) h_ratio_nonneg w_2 hS
  rw [hsq, main_theorem_assembly_3]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_ratio_nonneg (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem main_lower_bound_k_plus_one_finite_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = foldr_update v →
      dist (D.z (Fin.last k)) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) ≤ e₀ →
      k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st + lo * sum_up e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨c₀, -, construction_bound⟩ := main_existence_threshold_linear_form_height_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J k ν hν hk
    diff_helper σ' hσ1 h_lo_bound_2 w_2 hΛ h_det_norm_lower_bound Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D h_valuation_bound_6 hDz h_12 intro_hyp
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, hε, hb, h_kernel_bound_2⟩ := construction_bound c hc w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_qp_pair J σ' h_lo_bound_2 h_det_norm_lower_bound Z h_mem_z
  obtain ⟨hsq, main_theorem_assembly_3, bound_monotone_exponent, h_log_height_6⟩ := zero_state_yields_zero_quantities e sc.n house_zero_eq_zero_house_function_and_theta_polynomials
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_ratio_nonneg : 0 ≤ hi := by linarith
  have epsilon_minus_one_mem : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm_from_origin (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm_from_origin (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_triangle_inequality_scaled (hDz u) (hε _ (diff_helper u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := norm_triangle_inequality_scaled intro_hyp (h_kernel_bound_2 (fun z π => e.rel_update v z (e.up π)))
    rw [Real.coe_toNNReal _ h_lo_nonneg_2] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := lower_bound_pairing D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inverse_power_simplify (by linarith) c₁) epsilon_minus_one_mem (hε s h_exp_bound_35)
    (hb s h_exp_bound_35) h_ratio_nonneg w_2 hS
  rw [hsq, main_theorem_assembly_3, bound_monotone_exponent]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_ratio_nonneg (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem main_lower_bound_k_plus_one_infinite_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ≤ e₀ →
      k * σ' * sum_st_diagonal sc.n st + hi * sum_lo_plus_inr e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨c₀, -, construction_bound⟩ := main_existence_threshold_linear_form_height_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta h_qp_pair J k ν hν hk
    diff_helper σ' hσ1 h_lo_bound_2 w_2 hΛ h_det_norm_lower_bound Z h_mem_z e₀ he₀ s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 hDz h_12 intro_hyp
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, hε, hb, h_kernel_bound_2⟩ := construction_bound c hc w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_qp_pair J σ' h_lo_bound_2 h_det_norm_lower_bound Z h_mem_z
  obtain ⟨hsq, main_theorem_assembly_3, bound_monotone_exponent, h_log_height_6⟩ := zero_state_yields_zero_quantities e sc.n house_zero_eq_zero_house_function_and_theta_polynomials
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_ratio_nonneg : 0 ≤ hi := by linarith
  have epsilon_minus_one_mem : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm_from_origin (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm_from_origin (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_triangle_inequality_scaled (hDz u) (hε _ (diff_helper u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := norm_triangle_inequality_scaled intro_hyp (h_kernel_bound_2 (fun z x => z (pl_or_aux_to_sigma e x)))
    rw [Real.coe_toNNReal _ h_ratio_nonneg] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := lower_bound_pairing D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inverse_power_simplify (by linarith) c₁) epsilon_minus_one_mem (hε s h_exp_bound_35)
    (hb s h_exp_bound_35) h_ratio_nonneg w_2 hS
  rw [hsq, h_log_height_6]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_ratio_nonneg (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
