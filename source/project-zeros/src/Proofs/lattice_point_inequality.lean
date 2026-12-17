module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.energy_bound_induction
public import Proofs.local_process_bounds
public import Proofs.matrix_height_inequality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem main_inequality_k_points (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) → (∀ u, D₁.g u = foldr_update (ν u)) →
      (∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) →
        inner_product_form (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨c₀, -, h_set_eq_singleton⟩ := lattice_approximation_bounds.main_approximation_bound_lattice_approximation_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_m_le_theta h_qp_pair J k ν hν hk
    h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 w_2 R hR1 valuation_compat valuation_compat_expansion B' Z h_omega_bound_2 e₀ he₀ s h_exp_bound_35 hs D D₁ h_valuation_bound_6 h_d1_shift hDz h_context_item h_rewrite
  obtain ⟨hU, hA1, hA2, coeff_map_2, homogeneous_ideal_mem, hF, h_rank_function, affine_theta_formula, h_epsilon_bound, rho_lower_bound, h_sum_bound_25, hT, hε0, epsilon_minus_one_mem⟩ :=
    h_set_eq_singleton c hc w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_m_le_theta h_qp_pair J σ' hσ1 h_lo_bound_2 R valuation_compat B' Z h_omega_bound_2
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_snd_is_valid (Φ := Box Q) (Γ := Box N))
  have hB : uniform_random_variable B' := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_fst_is_valid (Γ := Box Q) (Φ := Box N))
  obtain ⟨w_nhds_subset, h_surj_on, hu_witness, -⟩ := hU s h_exp_bound_35
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_sigma_exists : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) ≤
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := pairwise_distinct_projections.norm_shifted_distance_bound ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))
      ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    linarith
  have one_minus_eps_commutes_with_ad : stabilizer_of_coloring B' (σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := (fixed_set_of_cocycle_nonempty_closed B').1.smul σ' _ (W_Z_satisfies_predicate hB.1)
  have almost_every : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm_from_origin y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := weight_and_locality_bounds.weight_triangle_inequality_weight_and_locality_bounds y (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    have e2 := pairwise_distinct_projections.subadditivity_of_seminorm (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [norm_smul_nnreal, norm_smul_nnreal] at e2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_sigma_exists
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left hF h_sigma_exists
    linarith
  have h_card_bound_25 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_epsilon_bound h_card_bound_25
  have h1 : ∀ u, dist (D₁.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [h_rewrite u]; exact (hU (ν u) (diff_helper u)).2.2.2
  have core := height_shift_inequality.height_shift_bound_height_shift_inequality (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs h_omega_bound_2 D D₁ h_valuation_bound_6 h_d1_shift
    (fun u => σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) (fun _ => σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    (fun u => (fixed_set_of_cocycle_nonempty_closed Z).1.smul σ' _ ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).fix Z one_point_weighted_sum_probabilistic_independence_bounds)) (fun _ => one_minus_eps_commutes_with_ad) hDz h1
    ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z)
    ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).fix Z one_point_weighted_sum_probabilistic_independence_bounds) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).mean Z one_point_weighted_sum_probabilistic_independence_bounds) w_nhds_subset
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have log_lead_exists : norm_from_origin (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := pairwise_distinct_projections.evaluated_point_norm_bound_by_sum D₁ hp0
    have e2 : ∑ u, norm_from_origin (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => almost_every (ν u) (diff_helper u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have eval_rename_sum_inr_eq_aeval_map : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have ball_image_subset := height_shift_inequality.main_inequality_estimate_height_shift_inequality (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    from_membership (Nat.cast_nonneg k) (by linarith) (norm_nonneg_normed_cone_structure_3 _) h_surj_on hu_witness hA1 hA2 coeff_map_2 homogeneous_ideal_mem h_sum_bound_25 hε0.le epsilon_minus_one_mem h_sigma_fst hT he₀
    (by norm_num) (by norm_num) (norm_nonneg_normed_cone_structure_3 _) hnx (by rw [hsum]) log_lead_exists
  linarith

theorem main_inequality_k_plus_one_finite_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = foldr_update (ν u)) → D.g (Fin.last k) = foldr_update v → D₁.g (Fin.last k) = foldr_update v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) →
      D₁.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) ⊞₂
        lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B')) →
        inner_product_form (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨c₀, -, h_set_eq_singleton⟩ := lattice_approximation_bounds.main_approximation_bound_lattice_approximation_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_m_le_theta h_qp_pair J k ν hν hk
    diff_helper σ' hσ1 h_lo_bound_2 w_2 R hR1 valuation_compat valuation_compat_expansion B' Z h_omega_bound_2 e₀ he₀ s h_exp_bound_35 hs v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D D₁ h_valuation_bound_6 h_d1_shift h_12 h_last_case hDz intro_hyp
    h_context_item h_rewrite h_aux_3
  obtain ⟨hU, hA1, hA2, coeff_map_2, homogeneous_ideal_mem, hF, h_rank_function, affine_theta_formula, h_epsilon_bound, rho_lower_bound, h_sum_bound_25, hT, hε0, epsilon_minus_one_mem⟩ :=
    h_set_eq_singleton c hc w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_m_le_theta h_qp_pair J σ' hσ1 h_lo_bound_2 R valuation_compat B' Z h_omega_bound_2
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_snd_is_valid (Φ := Box Q) (Γ := Box N))
  have hB : uniform_random_variable B' := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_fst_is_valid (Γ := Box Q) (Φ := Box N))
  obtain ⟨w_nhds_subset, h_surj_on, hu_witness, -⟩ := hU s h_exp_bound_35
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_sigma_exists : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) ≤
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := pairwise_distinct_projections.norm_shifted_distance_bound ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))
      ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    linarith
  have one_minus_eps_commutes_with_ad : stabilizer_of_coloring B' (σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := (fixed_set_of_cocycle_nonempty_closed B').1.smul σ' _ (W_Z_satisfies_predicate hB.1)
  have almost_every : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm_from_origin y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := weight_and_locality_bounds.weight_triangle_inequality_weight_and_locality_bounds y (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    have e2 := pairwise_distinct_projections.subadditivity_of_seminorm (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [norm_smul_nnreal, norm_smul_nnreal] at e2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_sigma_exists
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left hF h_sigma_exists
    linarith
  have h_card_bound_25 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_epsilon_bound h_card_bound_25
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have height_of_finite_family_nonneg : 0 ≤ lo := by linarith
  have main_approximation_existence_e7_padic_matrix_and_dense_action : 4 * lo ≤ k * σ' := by linarith
  have hn1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) ≤ sc.T := h_rank_function (fun (z : Box N) π => e.rel_update v z (e.up π))
  have hn2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B')) ≤ sc.T := affine_theta_formula (fun (z : Box Q) π => e.rel_update v z (e.up π))
  have radius_bound : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ height_of_finite_family_nonneg]
    have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
    have e1 := mul_le_mul_of_nonneg_left rho_lower_bound height_of_finite_family_nonneg
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) h_min_spec
    linarith
  have hlast := lattice_approximation_bounds.dist_sum_rounding_bound (weight_and_locality_bounds.loc_composed_with_map one_point_weighted_sum_probabilistic_independence_bounds.1 (fun (z : Box N) π => e.rel_update v z (e.up π))) (weight_and_locality_bounds.loc_composed_with_map hB.1 (fun (z : Box Q) π => e.rel_update v z (e.up π)))
    (by linarith) hε0 epsilon_minus_one_mem hn1 hn2 lo.toNNReal radius_bound
  obtain ⟨ν', h_coeff_eq_2, nu_last_eq_v⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [nu_last_eq_v, h_coeff_eq_2] at hab; exact absurd hab.symm (nu_lt_one j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [nu_last_eq_v, h_coeff_eq_2] at hab; exact absurd hab (nu_lt_one i)
      | cast j => rw [h_coeff_eq_2, h_coeff_eq_2] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [nu_last_eq_v]; exact integrality_under_hasse_derivative_property
    | cast j => rw [h_coeff_eq_2]; exact hs j
  have h_deriv_expansion : ∀ u, D.g u = foldr_update (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [nu_last_eq_v]; exact h_12
    | cast j => rw [h_coeff_eq_2]; exact h_valuation_bound_6 j
  have shift_value_eq : ∀ u, D₁.g u = foldr_update (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [nu_last_eq_v]; exact h_last_case
    | cast j => rw [h_coeff_eq_2]; exact h_d1_shift j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z))
      (fun u => σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨quadratic_form_eval_sieve_constructions, diophantine_condition_pos, hQl⟩ : ∃ quadratic_form_eval_sieve_constructions : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, quadratic_form_eval_sieve_constructions u.castSucc = σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ∧
      quadratic_form_eval_sieve_constructions (Fin.last k) = lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B'))
      (fun _ => σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_seq, h_local_choice, delta_eq_one⟩ : ∃ h_seq : Fin (k + 1) → ℝ, (∀ u : Fin k, h_seq u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_seq (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, stabilizer_of_coloring Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact weight_and_locality_bounds.loc_scaled_composition_bound one_point_weighted_sum_probabilistic_independence_bounds.1 (fun (z : Box N) π => e.rel_update v z (e.up π)) _
    | cast j => rw [hPc j]; exact (fixed_set_of_cocycle_nonempty_closed Z).1.smul σ' _ ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν j) N).fix Z one_point_weighted_sum_probabilistic_independence_bounds)
  have hQ : ∀ u, stabilizer_of_coloring B' (quadratic_form_eval_sieve_constructions u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact weight_and_locality_bounds.loc_scaled_composition_bound hB.1 (fun (z : Box Q) π => e.rel_update v z (e.up π)) _
    | cast j => rw [diophantine_condition_pos j]; exact one_minus_eps_commutes_with_ad
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact intro_hyp
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ quadratic_form_eval_sieve_constructions u) ≤ h_seq u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, delta_eq_one, h_aux_3]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ height_of_finite_family_nonneg]
      linarith
    | cast j => rw [hPc j, diophantine_condition_pos j, h_local_choice j, h_rewrite j]; exact (hU (ν j) (diff_helper j)).2.2.2
  have core := height_shift_inequality.height_shift_bound_height_shift_inequality hν' hs' h_omega_bound_2 D D₁ h_deriv_expansion shift_value_eq P quadratic_form_eval_sieve_constructions hP hQ h0 h1
    ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z)
    ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).fix Z one_point_weighted_sum_probabilistic_independence_bounds) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).mean Z one_point_weighted_sum_probabilistic_independence_bounds) w_nhds_subset
  have norm_bound_d1 : ∀ j : Fin k, norm_from_origin (D₁.z j.castSucc) ≤ h_seq j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, diophantine_condition_pos j, h_local_choice j] at e1
    rw [h_local_choice j]
    exact almost_every (ν j) (diff_helper j) _ e1
  have h_norm_from_origin_bound : norm_from_origin (D₁.z (Fin.last k)) ≤ h_seq (Fin.last k) + 2 * lo * sc.T := by
    have e1 := weight_and_locality_bounds.weight_triangle_inequality_weight_and_locality_bounds (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ quadratic_form_eval_sieve_constructions (Fin.last k))
    have e2 := pairwise_distinct_projections.subadditivity_of_seminorm (P (Fin.last k)) (quadratic_form_eval_sieve_constructions (Fin.last k))
    have eval_rename_sum_inr_eq_aeval_map : norm_from_origin (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]; exact mul_le_mul_of_nonneg_left hn1 height_of_finite_family_nonneg
    have bounded_rational_projection_from_linear_map : norm_from_origin (quadratic_form_eval_sieve_constructions (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]; exact mul_le_mul_of_nonneg_left hn2 height_of_finite_family_nonneg
    linarith [h1 (Fin.last k)]
  have fiber_sum_bound_chart_section_projection := weight_and_locality_bounds.sum_delta_bound h_seq (fun u => norm_from_origin (D₁.z u)) h_sigma_exists hε0.le valuation_subring_integral height_of_finite_family_nonneg main_approximation_existence_e7_padic_matrix_and_dense_action h_local_choice delta_eq_one norm_bound_d1 h_norm_from_origin_bound
  have log_lead_exists := (pairwise_distinct_projections.evaluated_point_norm_bound_by_sum D₁ hp0).trans fiber_sum_bound_chart_section_projection.2
  have ball_image_subset := height_shift_inequality.main_inequality_estimate_height_shift_inequality (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) from_membership (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (norm_nonneg_normed_cone_structure_3 _) h_surj_on hu_witness hA1 hA2
    coeff_map_2 homogeneous_ideal_mem h_sum_bound_25 hε0.le epsilon_minus_one_mem h_sigma_fst hT he₀ (by norm_num) (by norm_num) (norm_nonneg_normed_cone_structure_3 _) hnx fiber_sum_bound_chart_section_projection.1 log_lead_exists
  linarith

theorem main_inequality_k_plus_one_infinite_point (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = foldr_update (ν u)) → D.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty →
      D₁.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) →
      D₁.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂
        hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) →
        inner_product_form (D₁.mk_step_function_data.support_pair ((s : ℚ), 1)) ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) := by
  obtain ⟨c₀, -, h_set_eq_singleton⟩ := lattice_approximation_bounds.main_approximation_bound_lattice_approximation_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_m_le_theta h_qp_pair J k ν hν hk
    diff_helper σ' hσ1 h_lo_bound_2 w_2 R hR1 valuation_compat valuation_compat_expansion B' Z h_omega_bound_2 e₀ he₀ s h_exp_bound_35 hs D D₁ h_valuation_bound_6 h_d1_shift h_12 h_last_case hDz intro_hyp
    h_context_item h_rewrite h_aux_3
  obtain ⟨hU, hA1, hA2, coeff_map_2, homogeneous_ideal_mem, hF, h_rank_function, affine_theta_formula, h_epsilon_bound, rho_lower_bound, h_sum_bound_25, hT, hε0, epsilon_minus_one_mem⟩ :=
    h_set_eq_singleton c hc w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_m_le_theta h_qp_pair J σ' hσ1 h_lo_bound_2 R valuation_compat B' Z h_omega_bound_2
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_snd_is_valid (Φ := Box Q) (Γ := Box N))
  have hB : uniform_random_variable B' := uniform_random_variable.comp h_omega_bound_2 (matrix_word_data.prod_fst_is_valid (Γ := Box Q) (Φ := Box N))
  obtain ⟨w_nhds_subset, h_surj_on, hu_witness, -⟩ := hU s h_exp_bound_35
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_sigma_exists : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm_from_origin ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) ≤
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := pairwise_distinct_projections.norm_shifted_distance_bound ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))
      ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    linarith
  have one_minus_eps_commutes_with_ad : stabilizer_of_coloring B' (σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := (fixed_set_of_cocycle_nonempty_closed B').1.smul σ' _ (W_Z_satisfies_predicate hB.1)
  have almost_every : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm_from_origin y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := weight_and_locality_bounds.weight_triangle_inequality_weight_and_locality_bounds y (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    have e2 := pairwise_distinct_projections.subadditivity_of_seminorm (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    rw [norm_smul_nnreal, norm_smul_nnreal] at e2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_sigma_exists
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left hF h_sigma_exists
    linarith
  have h_card_bound_25 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_epsilon_bound h_card_bound_25
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have height_of_finite_family_nonneg : 0 ≤ hi := by linarith
  have main_approximation_existence_e7_padic_matrix_and_dense_action : 4 * hi ≤ k * σ' := by linarith
  have hn1 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ≤ sc.T := h_rank_function (fun (z : Box N) (x : Pl ⊕ h_pl_type) => z (pl_or_aux_to_sigma e x))
  have hn2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ≤ sc.T := affine_theta_formula (fun (z : Box Q) (x : Pl ⊕ h_pl_type) => z (pl_or_aux_to_sigma e x))
  have radius_bound : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ height_of_finite_family_nonneg]
    have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
    have e1 := mul_le_mul_of_nonneg_left rho_lower_bound height_of_finite_family_nonneg
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) h_min_spec
    linarith
  have hlast := lattice_approximation_bounds.dist_sum_rounding_bound (weight_and_locality_bounds.loc_composed_with_map one_point_weighted_sum_probabilistic_independence_bounds.1 (fun (z : Box N) (x : Pl ⊕ h_pl_type) => z (pl_or_aux_to_sigma e x))) (weight_and_locality_bounds.loc_composed_with_map hB.1 (fun (z : Box Q) (x : Pl ⊕ h_pl_type) => z (pl_or_aux_to_sigma e x)))
    (by linarith) hε0 epsilon_minus_one_mem hn1 hn2 hi.toNNReal radius_bound
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z))
      (fun u => σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨quadratic_form_eval_sieve_constructions, diophantine_condition_pos, hQl⟩ : ∃ quadratic_form_eval_sieve_constructions : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, quadratic_form_eval_sieve_constructions u.castSucc = σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ∧
      quadratic_form_eval_sieve_constructions (Fin.last k) = hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B'))
      (fun _ => σ' • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_seq, h_local_choice, delta_eq_one⟩ : ∃ h_seq : Fin (k + 1) → ℝ, (∀ u : Fin k, h_seq u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_seq (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, stabilizer_of_coloring Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact weight_and_locality_bounds.loc_scaled_composition_bound one_point_weighted_sum_probabilistic_independence_bounds.1 (fun (z : Box N) (x : Pl ⊕ h_pl_type) => z (pl_or_aux_to_sigma e x)) _
    | cast j => rw [hPc j]; exact (fixed_set_of_cocycle_nonempty_closed Z).1.smul σ' _ ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν j) N).fix Z one_point_weighted_sum_probabilistic_independence_bounds)
  have hQ : ∀ u, stabilizer_of_coloring B' (quadratic_form_eval_sieve_constructions u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact weight_and_locality_bounds.loc_scaled_composition_bound hB.1 (fun (z : Box Q) (x : Pl ⊕ h_pl_type) => z (pl_or_aux_to_sigma e x)) _
    | cast j => rw [diophantine_condition_pos j]; exact one_minus_eps_commutes_with_ad
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact intro_hyp
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ quadratic_form_eval_sieve_constructions u) ≤ h_seq u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, delta_eq_one, h_aux_3]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ height_of_finite_family_nonneg]
      linarith
    | cast j => rw [hPc j, diophantine_condition_pos j, h_local_choice j, h_rewrite j]; exact (hU (ν j) (diff_helper j)).2.2.2
  have core := infinite_place_height.height_inequality_infinite_place hν hs h_omega_bound_2 D D₁ h_valuation_bound_6 h_d1_shift h_12 h_last_case P quadratic_form_eval_sieve_constructions hP hQ h0 h1
    ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z)
    ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).fix Z one_point_weighted_sum_probabilistic_independence_bounds) ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).mean Z one_point_weighted_sum_probabilistic_independence_bounds) w_nhds_subset
  have norm_bound_d1 : ∀ j : Fin k, norm_from_origin (D₁.z j.castSucc) ≤ h_seq j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, diophantine_condition_pos j, h_local_choice j] at e1
    rw [h_local_choice j]
    exact almost_every (ν j) (diff_helper j) _ e1
  have h_norm_from_origin_bound : norm_from_origin (D₁.z (Fin.last k)) ≤ h_seq (Fin.last k) + 2 * hi * sc.T := by
    have e1 := weight_and_locality_bounds.weight_triangle_inequality_weight_and_locality_bounds (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ quadratic_form_eval_sieve_constructions (Fin.last k))
    have e2 := pairwise_distinct_projections.subadditivity_of_seminorm (P (Fin.last k)) (quadratic_form_eval_sieve_constructions (Fin.last k))
    have eval_rename_sum_inr_eq_aeval_map : norm_from_origin (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]; exact mul_le_mul_of_nonneg_left hn1 height_of_finite_family_nonneg
    have bounded_rational_projection_from_linear_map : norm_from_origin (quadratic_form_eval_sieve_constructions (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]; exact mul_le_mul_of_nonneg_left hn2 height_of_finite_family_nonneg
    linarith [h1 (Fin.last k)]
  have fiber_sum_bound_chart_section_projection := weight_and_locality_bounds.sum_delta_bound h_seq (fun u => norm_from_origin (D₁.z u)) h_sigma_exists hε0.le valuation_subring_integral height_of_finite_family_nonneg main_approximation_existence_e7_padic_matrix_and_dense_action h_local_choice delta_eq_one norm_bound_d1 h_norm_from_origin_bound
  have log_lead_exists := (pairwise_distinct_projections.evaluated_point_norm_bound_by_sum D₁ hp0).trans fiber_sum_bound_chart_section_projection.2
  have ball_image_subset := height_shift_inequality.main_inequality_estimate_height_shift_inequality (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) from_membership (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (norm_nonneg_normed_cone_structure_3 _) h_surj_on hu_witness hA1 hA2
    coeff_map_2 homogeneous_ideal_mem h_sum_bound_25 hε0.le epsilon_minus_one_mem h_sigma_fst hT he₀ (by norm_num) (by norm_num) (norm_nonneg_normed_cone_structure_3 _) hnx fiber_sum_bound_chart_section_projection.1 log_lead_exists
  linarith

end spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
