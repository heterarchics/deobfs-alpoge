module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.energy_bound_induction
public import Proofs.box_character_product

public import Proofs.swap_approximation
public import Proofs.entropy_norm_error_bounds
public import Proofs.gauss_sum_inequality
public import Proofs.parameter_bound_inequality
public import Proofs.polynomial_analytic_bounds
public import Proofs.empty_module_14
public import Proofs.linear_form_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property

set_option maxHeartbeats 800000 in
theorem main_lower_bound_sieve_lower_bounds_and_characters (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = foldr_update (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) →
      D.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty →
      D.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂
        hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) →
      k * σ' * sum_st_diagonal sc.n st + hi * sum_lo_plus_inr e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        inner_product_form (D.mk_step_function_data.support_pair ((s : ℚ), 1)) ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))) := by
  obtain ⟨conditional_weight_function, hP⟩ := modular_form_inequalities.asymptotic_inequality_existence hS (c₁ + 8)
  obtain ⟨cS, w_omega_bound⟩ := swap_approximation.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := entropy_norm_error_bounds.main_three_way_error_bound hS
  obtain ⟨combined_param, hA⟩ := approximation_bounds_3.main_bound_approximation_bounds_4 hS (c₁ + 8)
  refine ⟨conditional_weight_function + cS + cN + combined_param + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g quadratic_fourier_bound hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ h_m_le_theta
    h_qp_pair J k ν hν k_at_least_three h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 hΛ R hR1 prop_preserved_equiv valuation_compat B' Z hU s h_exp_bound_35 h_sum_bound_5 D h_valuation_bound_6 coproduct_pair_prop hDz h_12 intro_hyp
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with t_def
  have height_of_finite_family_nonneg : 0 < t := by rw [t_def]; exact inv_pos.mpr (pow_pos valuation_subring_integral _)
  have cast_expansion_eq : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := h_sc_lower_bound.trans (le_self_pow₀ analytic_approx (by omega))
  have t_ge_hundred : t ≤ 1 / 100 := by
    rw [t_def, one_div]; exact inv_anti₀ (by norm_num) cast_expansion_eq
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [t_def, pow_add]; field_simp
  have t_pow_le_truncation : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have k_le_t_2 : (k : ℝ) ≤ sc.T := h_length_bound_2.trans t_pow_le_truncation
  have two_k_le_38kq : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_le_one : 1 ≤ lo := h_sigma_fst.trans h_lo_bound_2
  have one_le_hi_2 : (1 : ℝ) ≤ hi := h_lo_le_one.trans hlh
  have h_sigma_exists : (0 : ℝ) ≤ σ' := by linarith
  have h_approx_cond_14 : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right two_k_le_38kq h_sigma_exists
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans t_pow_le_truncation
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.prime_lower_bound_2 P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.scaled_component_has P0 hP0).2
  have h_log_y_eq : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_pow_lt_one
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have norm_eq_self_2 : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left h_log_y_eq quadratic_form_real_part_nonnegativity
    linarith [sc.log_bound_34]
  have h_applied_8 : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans norm_eq_self_2
  have pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.log_q_bound_4 α).trans (by linarith)
  obtain ⟨D', hg', hR', h_frobenius, h_last_component_53, box_extension_bound, h_homog_component, homogeneous_component_preserved_under_move⟩ :=
    w_omega_bound c (by omega) w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC J ν h_length_bound_2 diff_helper σ' hσ1 hi (h_lo_bound_2.trans hlh) h_card_bound_25 R hR1 prop_preserved_equiv
      valuation_compat B' Z hU D coproduct_pair_prop hDz intro_hyp
  have h_meet_step := hN c (by omega) w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_lo_le_one sc.T h_applied_8 pair_second_component J
  have h_lattice_norm_bound := hN c (by omega) w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_lo_le_one Θ h_m_le_theta h_qp_pair J
  set Y := (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)) with h_y_def_4
  have pow_k_eq_16 : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg valuation_subring_integral.le valuation_subring_integral.le
    linarith
  have h_sep : norm_from_origin Y ≤ 4 * sc.T :=
    norm_polynomial_analytic_bounds.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) (by linarith) ((h_meet_step s h_exp_bound_35 B' Z hU).1.trans pow_k_eq_16)
  have nat_le_mul_height_2 : ∀ u : Fin k, norm_from_origin ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ 4 * sc.T := fun u =>
    norm_polynomial_analytic_bounds.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) (by linarith) ((h_meet_step (ν u) (diff_helper u) B' Z hU).2.1.trans pow_k_eq_16)
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ≤ 4 * sc.T :=
    norm_polynomial_analytic_bounds.square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) (by linarith) ((h_meet_step s h_exp_bound_35 B' Z hU).2.2.trans pow_k_eq_16)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with eta_def_3
  set combined_structural_conditions_analytic_coordinate_subalgebra : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with h_combined_def
  have h_claim_3 : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have h_cc_nonzero : 0 ≤ η := by rw [eta_def_3]; have := mul_nonneg h_claim_3 height_of_finite_family_nonneg.le; linarith
  have height_eq_one_when_in_ring : t ≤ 1 := t_ge_hundred.trans (by norm_num)
  have h_exp_eta_le : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left height_eq_one_when_in_ring h_claim_3
    rw [eta_def_3]; linarith
  have combined_bound_2 : combined_structural_conditions_analytic_coordinate_subalgebra ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left analytic_approx h_claim_3
    rw [h_combined_def]; linarith
  have h_exists_index : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ η := fun u =>
    (box_extension_bound u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) height_of_finite_family_nonneg.le
      rw [eta_def_3]; linarith)
  have h_dist_le_eta : dist (D'.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ≤ η := h_homog_component.trans (by
    have := mul_nonneg h_sigma_exists height_of_finite_family_nonneg.le
    rw [eta_def_3]; linarith)
  have h_combined_conditions : ∀ u, norm_from_origin (D'.z u) ≤ combined_structural_conditions_analytic_coordinate_subalgebra := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := norm_polynomial_analytic_bounds.triangle_inequality_norm (D'.z (Fin.last k)) (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B'))
      have h2 : norm_from_origin (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z) ⊞₂ hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e B')) ≤ hi * (4 * sc.T) := by
        rw [← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left log_lead_exists (by linarith)
      have h3 := mul_nonneg h_sigma_exists valuation_subring_integral.le
      rw [h_combined_def]; linarith
    | cast u =>
      have h1 := norm_polynomial_analytic_bounds.triangle_inequality_norm (D'.z u.castSucc) (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))
      have h2 : norm_from_origin (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [normed_smul_metric_space.norm_smul_nnreal]; exact mul_le_mul_of_nonneg_left (nat_le_mul_height_2 u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) valuation_subring_integral.le
      have h4 := h_exists_index u
      rw [h_combined_def]; linarith
  have h_cutoff_est : ∀ u : Fin k, D'.g u.castSucc = foldr_update (ν u) := fun u => by rw [hg']; exact h_valuation_bound_6 u
  have h_g_ne_zero : D'.g (Fin.last k) = matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty := by rw [hg']; exact h_12
  have h_intro_56 := hP c (by omega) w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν k_at_least_three h_length_bound_2 diff_helper σ'
    hσ1 h_lo_bound_2 h_card_bound_25 hΛ B' Z hU s h_exp_bound_35 h_sum_bound_5 D' h_cutoff_est h_g_ne_zero η combined_structural_conditions_analytic_coordinate_subalgebra h_cc_nonzero h_exp_eta_le combined_bound_2 h_combined_conditions h_exists_index h_dist_le_eta
  have h_x_le_u : uniform_random_variable (fun o => zmod_shift_add (B' o) (Z o)) := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map (shifted_pair B' Z) hU
  have hy : w.approximation_sequence Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g quadratic_fourier_bound hG e st m l L q₀ N Q H hC J s h_exp_bound_35 _ h_x_le_u
  have hy0 : Y.step_mean = 0 := (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).mean _ h_x_le_u
  have one_le_h : 1 ≤ H := hC.H_at_least_one
  have h_log_finrank_le : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.h_log_bound_128
    have h4 := mul_le_mul_of_nonneg_right h_sc_lower_bound valuation_subring_integral.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have nonvanishing_log_representation : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    h_log_finrank_le _ (diff_helper v)
  have h_log_card_bound_5 : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := h_log_finrank_le _ h_exp_bound_35
  set S : ℝ := 2 * (D'.total_rank_sum : ℝ) + sc.G ^ 4 + 2 with h_s_def_2
  have h_matrix_eq : (D'.total_rank_sum : ℝ) = (k + 1) * R := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have h_valuation_compat : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg h_sigma_exists (pow_nonneg (by linarith) 5)
    linarith
  have h_uniform_finrank : (1 : ℝ) ≤ D'.total_rank_sum := by
    rw [h_matrix_eq]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_ratio_quantity_eq
  have h_zero_ne_k : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have total_rank_bound : (D'.total_rank_sum : ℝ) ≤ 2 * X ^ 8 := by
    rw [h_matrix_eq]; exact norm_polynomial_analytic_bounds.polynomial_bound_kR analytic_approx h_ideal_gen_prop h_sigma_fst k_le_t_2 (by linarith) valuation_compat
  have h_sum_nonneg_8 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => entropy_structure.nonneg_D_when_N_zero w.d (h_frobenius v)
  have h_weighted_bound_4 : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => h_last_component_53 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact norm_polynomial_analytic_bounds.polynomial_bound_sigma_hi analytic_approx h_ideal_gen_prop h_sigma_fst k_le_t_2 h_zero_ne_k h_approx_cond_14 (by linarith) h1
  have h_det_norm_lower_bound := parameter_bound_existence.main_inequality_estimate_parameter_bound_existence (total_rank_sum := (D'.total_rank_sum : ℝ)) (theta_automorphic_forms := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    h_sc_lower_bound h_ideal_gen_prop h_sigma_fst h_uniform_finrank total_rank_bound h_sum_nonneg_8 h_weighted_bound_4 hΛ (by omega) t_def h_s_def_2
  have h_a_2 : energy_bound_upper w D' sc.T + (energy_bound_lower w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.total_rank_sum : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.total_rank_sum : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.total_rank_sum))) +
        (∑ v, w.d.D (D'.z v) + (D'.total_rank_sum : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.total_rank_sum : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.total_rank_sum)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold energy_bound_upper energy_bound_lower; ring
  obtain ⟨K, hK0, h_algebra_map, k_subset_s⟩ := parameter_bound_existence.exists_K_with_bound (ε := 2 * t)
    (A := energy_bound_upper w D' sc.T + (energy_bound_lower w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.h_lambda_positive height_of_finite_family_nonneg.le (by rw [h_a_2]; exact h_det_norm_lower_bound)
  have hε : 2 * t + energy_bound_upper w D' sc.T / (K * sc.ω.Λ) +
      (energy_bound_lower w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + energy_bound_upper w D' sc.T / (K * sc.ω.Λ) +
        (energy_bound_lower w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (energy_bound_upper w D' sc.T + (energy_bound_lower w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact h_algebra_map
  have log_bound_8 := symplectic_adic_approximation.main_inequality_approximation w sc.ω D' ν h_cutoff_est h_g_ne_zero h_frobenius analytic_approx nonvanishing_log_representation s h_sum_bound_5 h_log_card_bound_5 hy hy0 height_of_finite_family_nonneg
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_s_def_2]; linarith)
    (by have : (0 : ℝ) ≤ D'.total_rank_sum := Nat.cast_nonneg _; rw [h_s_def_2]; linarith) hK0 h_intro_56 hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have bilinear_form_action_on_basis : dist (D.mk_step_function_data.support_pair ((s : ℚ), 1)) (D'.mk_step_function_data.support_pair ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => homogeneous_component_preserved_under_move v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := cross_inner_product_approx Y (D.mk_step_function_data.support_pair ((s : ℚ), 1)) (D'.mk_step_function_data.support_pair ((s : ℚ), 1))
  rw [inner_symm_normed_cone_structure Y, inner_symm_normed_cone_structure Y] at hip
  have h_triple_bound_2 := (abs_le.mp hip).1
  have finite_place_eq : norm_from_origin (D'.mk_step_function_data.support_pair ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * combined_structural_conditions_analytic_coordinate_subalgebra := by
    refine (spectral_character_approximation.linear_form_height_bounds.height_of_linear_combination_bound D' hp).trans ?_
    calc ∑ v, norm_from_origin (D'.z v) ≤ ∑ _v : Fin (k + 1), combined_structural_conditions_analytic_coordinate_subalgebra := Finset.sum_le_sum fun v _ => h_combined_conditions v
      _ = ((k : ℝ) + 1) * combined_structural_conditions_analytic_coordinate_subalgebra := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h_norm_sq_bound_9 : √(4 * (D'.total_rank_sum : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_s_def_2]; linarith) hK0.le :
      4 * (D'.total_rank_sum : ℝ) * K ≤ 8 * S * K)).trans k_subset_s
  set param_b_n_k_product := norm_from_origin Y with param_b_n_k_product_2
  set h_finite_place_log := norm_from_origin (D'.mk_step_function_data.support_pair ((s : ℚ), 1)) with h_norm_from_origin
  set schwarz_lemma_monotonicity := 2 * (t + 4 * t) + √(8 * S * K) with h_schwarz_support
  have h_param_b : 0 ≤ param_b_n_k_product := norm_nonneg_normed_cone_structure_3 _
  have h_choose_second : 0 ≤ h_finite_place_log := norm_nonneg_normed_cone_structure_3 _
  have h_degree_le : 0 ≤ schwarz_lemma_monotonicity := by rw [h_schwarz_support]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have h_e_eq_zero : schwarz_lemma_monotonicity ≤ 11 * t := by rw [h_schwarz_support]; linarith
  have from_membership : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have transition_matrix_existence : (0 : ℝ) ≤ k := by linarith
  have h_sigma_exists : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with h_span
  have h_w_nonneg_2 : 0 ≤ W := by
    rw [h_span]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h_sigma_exists) valuation_subring_integral.le) height_of_finite_family_nonneg.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 h_sep h_param_b (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg transition_matrix_existence h_sigma_exists) height_of_finite_family_nonneg.le)))
      _ = 40 * W := by rw [h_span]; ring
  have h_combined_bound_2 : combined_structural_conditions_analytic_coordinate_subalgebra ≤ 10 * (k * σ') * sc.T := combined_bound_2.trans (by gcongr)
  have h_deriv_sum : η ≤ 5 * (k * σ') := h_exp_eta_le.trans (by gcongr)
  have pfaffian_as_determinant_of_submatrix : t * (((k : ℝ) + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul h_approx_cond_14 (by linarith) height_of_finite_family_nonneg.le (by positivity)
      have nonneg_product_14 : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left analytic_approx nonneg_product_14
      linarith
    have a2 : ((k : ℝ) + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul from_membership a1 (by
        have h1 := mul_nonneg h_claim_3 height_of_finite_family_nonneg.le; have h2 := mul_nonneg h_claim_3 valuation_subring_integral.le
        rw [h_combined_def]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (combined_structural_conditions_analytic_coordinate_subalgebra + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 height_of_finite_family_nonneg.le
      _ = 32 * W := by rw [h_span]; ring
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) h_sigma_fst
  have h_unit_valuation : t * param_b_n_k_product ≤ 4 * W := by
    calc t * param_b_n_k_product ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left h_sep height_of_finite_family_nonneg.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right house_one_le_one_house_function_and_theta_polynomials (mul_nonneg valuation_subring_integral.le height_of_finite_family_nonneg.le)
          rw [h_span]; linarith
  have h_matroid_closure_2 : (h_finite_place_log + param_b_n_k_product) * schwarz_lemma_monotonicity ≤ 264 * W := by
    have a1 : h_finite_place_log + param_b_n_k_product ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have choice_2_aI1_n1_le_k0_2T : h_finite_place_log ≤ (2 * k) * (10 * (k * σ') * sc.T) := finite_place_eq.trans (mul_le_mul from_membership h_combined_bound_2 (by
        have h2 := mul_nonneg h_claim_3 valuation_subring_integral.le; rw [h_combined_def]; linarith) (by linarith))
      have choice_a_n1_bound : param_b_n_k_product ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := h_sep.trans (by
        have := mul_le_mul_of_nonneg_right house_one_le_one_house_function_and_theta_polynomials valuation_subring_integral.le
        linarith)
      linarith
    calc (h_finite_place_log + param_b_n_k_product) * schwarz_lemma_monotonicity ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 h_e_eq_zero h_degree_le (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) h_sigma_exists) valuation_subring_integral.le; linarith)
      _ = 264 * W := by rw [h_span]; ring
  have h_degree_triple_prop : schwarz_lemma_monotonicity ^ 2 / 2 ≤ 61 * W := by
    have a1 : schwarz_lemma_monotonicity ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ h_degree_le h_e_eq_zero 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left height_eq_one_when_in_ring height_of_finite_family_nonneg.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [h_span]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le house_one_le_one_house_function_and_theta_polynomials analytic_approx
      have := mul_le_mul_of_nonneg_right h1 height_of_finite_family_nonneg.le
      linarith
    linarith
  have h_dual_pair : √(4 * (D'.total_rank_sum : ℝ) * K) * param_b_n_k_product ≤ 4 * W := by
    calc √(4 * (D'.total_rank_sum : ℝ) * K) * param_b_n_k_product ≤ t * param_b_n_k_product := mul_le_mul_of_nonneg_right h_norm_sq_bound_9 h_param_b
      _ ≤ 4 * W := h_unit_valuation
  have h_witness_78 : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, h_span]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have reduction_coordinate_height_dichotomy : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left k_le_t_2 transition_matrix_existence
      have sigma_tendsto_2 : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg h_sigma_exists valuation_subring_integral.le) height_of_finite_family_nonneg.le
      have := mul_le_mul_of_nonneg_right h1 sigma_tendsto_2
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have product_nonneg_4 : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg transition_matrix_existence h_sigma_exists) height_of_finite_family_nonneg.le
      have := mul_le_mul_of_nonneg_right a1 product_nonneg_4
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have h_card_bound_17 : 14 * ((k : ℝ) + 1) * param_b_n_k_product + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + k)) / 2 := by
    have h_card_le_injective : 2 * Fintype.card Pl + Fintype.card h_pl_type = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have h_defect_lower_bound : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have coeff_eq_one : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.q_lower_bound α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
        have h4 := mul_le_mul h2 h3 valuation_subring_integral.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (h_sc_lower_bound.trans coeff_eq_one)
      exact h1.trans (h_qp_pair α)
    exact norm_polynomial_analytic_bounds.analytic_estimate_main_norm_polynomial_analytic_bounds k_at_least_three (by omega) (by omega) (by linarith) h_param_b h_m_le_theta (Nat.cast_nonneg _) h_defect_lower_bound
      (h_lattice_norm_bound s h_exp_bound_35 B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * param_b_n_k_product =
      4 * (((k : ℝ) + 1) * param_b_n_k_product) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product := by rw [eta_def_3]; ring
  have e2 : param_b_n_k_product * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * param_b_n_k_product) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product := by ring
  have eval_rename_sum_inr_eq_aeval_map : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * param_b_n_k_product := by ring
  have bounded_rational_projection_from_linear_map : 14 * ((k : ℝ) + 1) * param_b_n_k_product = 14 * (((k : ℝ) + 1) * param_b_n_k_product) := by ring
  have hdn := mul_le_mul_of_nonneg_left bilinear_form_action_on_basis h_param_b
  linarith [log_bound_8, h_triple_bound_2, hdn, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, hs1, pfaffian_as_determinant_of_submatrix, h_matroid_closure_2, h_degree_triple_prop, h_dual_pair, h_witness_78, h_card_bound_17]

end spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
