module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.energy_bound_induction
public import Proofs.main_inequality_points
public import Proofs.box_op_join_idempotent
public import Proofs.diophantine_inequality_main
public import Proofs.cocycle_fourier_bound
public import Proofs.approximation_bounded
public import Proofs.diophantine_approximation_bounds_2
public import Proofs.diophantine_chain_extension
public import Proofs.seminorm_sieve_bounds
public import Proofs.error_budget_std_hypotheses
public import Proofs.step_function_lipschitz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

set_option maxHeartbeats 800000 in
theorem main_sum_bound_theorem (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, integrated ℓ D.mk_step_function_data v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := main_approximation_existence_multidimensional_sieve hS 1
  obtain ⟨conditional_weight_function, hP⟩ := main_inequality_finite_point hS 1
  obtain ⟨nat_seq_to_real_seq, hI⟩ := main_inequality_infinite_point hS 1
  obtain ⟨cF, hF⟩ := main_diophantine_inequality_diophantine_approximation_bounds_10 hS
  refine ⟨mod_Mprime_lift + conditional_weight_function + nat_seq_to_real_seq + cF + (cF + 2) + 300 * (100 * (conditional_weight_function + nat_seq_to_real_seq + 1)) + 10, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H h_set_eq_singleton lo hi hsupp h_weighted_sum_eq hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hm hQ h_sep hH beta_in_t J k ν hν k_at_least_three h_length_bound_2 diff_helper or_nu1_ne_zero σ' hσ1 h_lo_bound_2 h_last_arg
    hΛ Z one_point_weighted_sum_probabilistic_independence_bounds D h_valuation_bound_6 coproduct_pair_prop hDz ℓ q => ?_⟩
  classical
  obtain ⟨h_sc_lower_bound, h_product_ge_one, log_height_nonneg, mf_height_exponent_bound, hn, cm_mul_x_le_l⟩ := seminorm_sieve_parameter_bounds.cardinality_and_parameter_bounds (by omega) hR hσ1 beta_in_t h_sep hΛ
  have h_pow_le_g : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_product_ge_one hc') hG
  have h_sieve_induction : ∀ c' : ℕ, c' ≤ c → sieve_data_structure_multidimensional_sieve c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    seminorm_sieve_parameter_bounds.condition_monotone_in_c_multidimensional_sieve hc' h_sc_lower_bound h_product_ge_one log_height_nonneg h_set_eq_singleton
  have quadratic_fourier_bound : ∀ c' : ℕ, c' ≤ c → main_hypothesis_bundle_main_sieve_estimate c' sc g := fun c' hc' => main_hypothesis_bundle_main_sieve_estimate.mono hc' hR
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) k_at_least_three)
  have sigma_le_pow : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_sigma_fst (by norm_num)
  have h_lo_nonneg_2 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_sigma_fst h_lo_bound_2)
  have h_ratio_nonneg : 0 ≤ hi := le_trans h_lo_nonneg_2.le hlh
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have one_le_h : (1 : ℝ) ≤ H := h_set_eq_singleton.H_at_least_one
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (conditional_weight_function + nat_seq_to_real_seq + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have h_theta_sq : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_indep_pair_25 : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have nonneg_bound_3 : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg h_cast_nonneg_4 _
  have hKP : 16 * (conditional_weight_function : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg nat_seq_to_real_seq : (0 : ℝ) ≤ nat_seq_to_real_seq)]
  have hKI : 16 * (nat_seq_to_real_seq : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg conditional_weight_function : (0 : ℝ) ≤ conditional_weight_function)]
  have h_k_lower_bound_3 : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg conditional_weight_function : (0 : ℝ) ≤ conditional_weight_function),
    (Nat.cast_nonneg nat_seq_to_real_seq : (0 : ℝ) ≤ nat_seq_to_real_seq)]
  have h_log_height_3 : error_budget_std_hypotheses.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨from_membership, h_sigma_fst, sigma_le_pow, hM1, mf_height_exponent_bound, h_sc_lower_bound, h_theta_sq, h_lo_nonneg_2, hlh, h_last_arg, Real.sqrt_nonneg _, h_k_lower_bound_3⟩
  obtain ⟨err, err_def⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      error_budget_std_hypotheses.single_element k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have b_pos_x := error_budget_std_hypotheses.error_budget_nonneg h_log_height_3
  have h_kronecker : 0 ≤ err := by
    rw [err_def]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) b_pos_x
  obtain ⟨hS0, hSn⟩ := bounds_diophantine_approximation_bounds_10 sc.n st h_lo_nonneg_2 hsupp h_weighted_sum_eq h_set_eq_singleton.le_one
  have trivial_action : sum_st_diagonal sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have h_sum_lower_bound : -(Fintype.card σ * Θ * hi) ≤ sum_st_difference_up_lo e sc.n st := by
    have h1 := lower_bound_on_weighted_sum_diophantine_approximation_bounds_10 e sc.n st h_lo_nonneg_2 h_ratio_nonneg hsupp h_set_eq_singleton.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) h_ratio_nonneg
    linarith
  obtain ⟨h_nonneg_decomp, m_ne_zero, h_log_sum_bound_3⟩ := nonneg_decomposition_of_sum e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have h_two_le : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have h_abs_bound_2 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ^ 2 ≤ sum_st_diagonal sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC mod_Mprime_lift le_rfl w sc g (quadratic_fourier_bound mod_Mprime_lift (by omega)) (h_pow_le_g mod_Mprime_lift (by omega)) e st m l L q₀ N Q H
      (h_sieve_induction mod_Mprime_lift (by omega)) J u hu).2.1 Z one_point_weighted_sum_probabilistic_independence_bounds
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := exists_basis_for_finite_type_map one_point_weighted_sum_probabilistic_independence_bounds
  have htop : B₀.top w.A.toadmissible_structure_entropy_decomposition_determinant = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z := hB₀.top
  have h_val_integrality : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := h_set_eq_singleton.q_lower_bound α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
    have valuation_bound_submodule_2 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log valuation_bound_submodule_2 (le_trans (le_mul_of_one_le_right valuation_bound_submodule_2.le h2) h1)
  have hlc : Real.log (Fintype.card (canonical_submodule_pair.Box N)) ≤ Fintype.card σ * Θ :=
    seminorm_sieve_parameter_bounds.box_card_log_bound N fun α => (h_val_integrality α).trans (hQ α)
  have h_log_card_bound_2 : Real.log (Fintype.card (canonical_submodule_pair.Box N)) ≤ sc.T ^ 2 := by
    have h1 := seminorm_sieve_parameter_bounds.box_card_log_bound (Θ := sc.T / 100) N fun α => (h_val_integrality α).trans (h_set_eq_singleton.log_q_bound_4 α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans h_set_eq_singleton.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have h_norm_sq_bound : norm_from_origin (B₀.top w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ Real.log (Fintype.card (canonical_submodule_pair.Box N)) := by
    have h := fourier_coefficient_log_cardinality_bound w B₀ Z hB₀ one_point_weighted_sum_probabilistic_independence_bounds id
    rw [htop]; exact h
  have h_norm_sq_bound_8 : norm_from_origin (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [evaluation_norm_boundary_invariance]; exact h_norm_sq_bound.trans hlc
  have norm_sq_bound_7 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (fourier_coefficient_log_cardinality_bound w B₀ Z hB₀ one_point_weighted_sum_probabilistic_independence_bounds (fun b x => b (pl_or_aux_to_sigma e x))).trans hlc
  have h_norm_sq_bound_7 : ∀ v : ℤ, norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (fourier_coefficient_log_cardinality_bound w B₀ Z hB₀ one_point_weighted_sum_probabilistic_independence_bounds (fun b π => e.rel_update v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := approximation_eventually_bounded w (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z))
  obtain ⟨R₂, hR₂⟩ := approximation_eventually_bounded w (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, h_remaining_30⟩ := approximation_eventually_bounded w (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, r_def⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have h_directed : dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)))
      (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact h_remaining_30 R (by omega)
  have submatrix_det_ne_zero : (matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [matrix_step_filtration_foundations.matrix_from_fin3, Matrix.det_fin_two]
  have h_matrix_ne_zero : ∀ u, D.g u 0 0 * matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [h_valuation_bound_6 u]; simp [matrix_step_filtration_foundations.matrix_from_fin3, foldr_update]
  obtain ⟨h_step_filtration, hgi, hzi, h_ev_eq, h_last_map, h_place_bound_2, coeff_bound_3⟩ := extend_fin_fun D (matrix_step_filtration_foundations.matrix_from_fin3 OnePoint.infty) submatrix_det_ne_zero h_matrix_ne_zero
    (matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z))) R (matrix_step_filtration_foundations.trunc_satisfies_bound R _)
  have group_morphism_eq_of_hom_eq : ∀ v : Fin 2, ∃ D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = foldr_update ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine extend_fin_fun D (foldr_update ((v : ℕ) : ℤ)) (by simp [foldr_update, Matrix.det_fin_two]) ?_ _ R (matrix_step_filtration_foundations.trunc_satisfies_bound R _)
    intro u
    rw [h_valuation_bound_6 u]
    have h0 := (or_nu1_ne_zero u).1
    have h1 := (or_nu1_ne_zero u).2
    fin_cases v <;> simp [foldr_update] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
      (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose derivation_structure_standard_etale_charts coeff_eval_eq evaluation_degree_bound_weighted_homogeneity_evaluation_integral mul_inv_cancel_2 hgl h_eval_vanishes radius_bound using group_morphism_eq_of_hom_eq
  have perm_valuation_pair : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * norm_from_origin (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st) + err := by
    intro u
    have derivation_valuation_transfer_from_hypotheses := h_abs_bound_2 (ν u) (diff_helper u)
    have hnz : norm_from_origin (D.z u) ≤ (σ' : ℝ) * norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := seminorm_sieve_parameter_bounds.norm_le_norm_add_dist w (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z)
      rw [norm_smul_nnreal] at h1
      linarith [hDz u]
    rw [err_def]
    exact error_budget_std_hypotheses.k2_nz2_bound h_log_height_3 hS0 trivial_action (norm_nonneg_normed_cone_structure_3 _) derivation_valuation_transfer_from_hypotheses (norm_nonneg_normed_cone_structure_3 _) hnz
  have bound_monotone_exponent := hF cF le_rfl w sc g (quadratic_fourier_bound cF (by omega)) (h_pow_le_g cF (by omega)) e st m l L q₀ N Q H (h_sieve_induction cF (by omega))
    lo hi hsupp h_weighted_sum_eq hlh Θ hm hQ h_sep beta_in_t J ν hν k_at_least_three h_length_bound_2 diff_helper (fun u => (or_nu1_ne_zero u).1) σ' hσ1 h_lo_bound_2 h_last_arg
    (cm_mul_x_le_l cF (by omega)) Z one_point_weighted_sum_probabilistic_independence_bounds D h_valuation_bound_6 coproduct_pair_prop hDz (0, 1) perm_valuation_pair
  have hh : norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st) -
      2 * k * ((σ' : ℝ) * sum_st_difference_up_lo e sc.n st) + err := by
    rw [err_def]; exact error_budget_std_hypotheses.F_bound_with_error_budget h_log_height_3 nonneg_bound_3 h_indep_pair_25 bound_monotone_exponent
  have hδ : 2 * norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ≤ err := by
    rw [err_def]; exact error_budget_std_hypotheses.bound_under_std_conditions h_log_height_3 hS0 trivial_action h_sum_lower_bound nonneg_bound_3 h_indep_pair_25 (norm_nonneg_normed_cone_structure_3 _) bound_monotone_exponent
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st) + 2 * k * hi * ((σ' : ℝ) * sum_lo_plus_inr e sc.n st) - err ≤
      norm_from_origin (h_step_filtration.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
    have term_ynvkff := hI nat_seq_to_real_seq le_rfl w sc g (quadratic_fourier_bound nat_seq_to_real_seq (by omega)) (h_pow_le_g nat_seq_to_real_seq (by omega)) e st m l L q₀ N Q H
      (h_sieve_induction nat_seq_to_real_seq (by omega)) lo hi hsupp h_weighted_sum_eq hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hm hQ J ν hν k_at_least_three h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_last_arg
      (cm_mul_x_le_l nat_seq_to_real_seq (by omega)) Z one_point_weighted_sum_probabilistic_independence_bounds (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (or_nu1_ne_zero u).1 h.symm)
      h_step_filtration (fun u => (hgi u).trans (h_valuation_bound_6 u)) (fun u => by rw [hzi u]; exact hDz u) h_last_map
      (by rw [h_place_bound_2]; exact h_directed.trans h_two_le)
    rw [pow_one, Int.cast_zero] at term_ynvkff
    have bounded_integer_matrix_span := seminorm_sieve_parameter_bounds.amgm_seminorm_bound w (h_step_filtration.mk_step_function_data.support_pair (0, 1))
      ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) 0 N).Y Z) (a := k * σ') (by positivity)
    have h_log_height_6 := error_budget_std_hypotheses.discriminant_bound_error_budget_std_hypotheses h_log_height_3 nat_seq_to_real_seq (Nat.cast_nonneg _) hKI (h_abs_bound_2 0 (by simp; linarith)) bounded_integer_matrix_span term_ynvkff
    rw [err_def]; linarith
  have v_le_bound_expr : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ h_matrix_step : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1),
      (∀ u : Fin k, h_matrix_step.g u.castSucc = D.g u) → (∀ u : Fin k, h_matrix_step.z u.castSucc = D.z u) →
      h_matrix_step.g (Fin.last k) = foldr_update v →
      dist (h_matrix_step.z (Fin.last k)) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st) - 2 * k * ((σ' : ℝ) * sum_st_difference_up_lo e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * sum_up e sc.n st) - err ≤ norm_from_origin (h_matrix_step.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
    intro v s h_intro_var_21 quad_eq_three_q integrality_under_hasse_derivative_property h_matrix_step alg_elem_in_bot_over_alg_closed coeff_complex_height_bound h_g_ne_zero h_zeta_prop
    have h_sum_bound_5 : ∀ u, s ≠ ν u := fun u h => by
      rcases quad_eq_three_q with h0 | h0
      · exact (or_nu1_ne_zero u).1 (h.symm.trans h0)
      · exact (or_nu1_ne_zero u).2 (h.symm.trans h0)
    have nu_lt_one : ∀ u, ν u ≠ v := fun u h => by
      rcases h_intro_var_21 with h0 | h0
      · exact (or_nu1_ne_zero u).1 (h.trans h0)
      · exact (or_nu1_ne_zero u).2 (h.trans h0)
    have h_exp_bound_35 : (|s| : ℝ) ≤ H := by
      rcases quad_eq_three_q with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have h_card_bound_31 := hP conditional_weight_function le_rfl w sc g (quadratic_fourier_bound conditional_weight_function (by omega)) (h_pow_le_g conditional_weight_function (by omega)) e st m l L q₀ N Q H
      (h_sieve_induction conditional_weight_function (by omega)) lo hi hsupp h_weighted_sum_eq hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hm hQ J ν hν k_at_least_three h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_last_arg
      (cm_mul_x_le_l conditional_weight_function (by omega)) Z one_point_weighted_sum_probabilistic_independence_bounds (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s h_exp_bound_35 h_sum_bound_5 v h_intro_var_21 nu_lt_one integrality_under_hasse_derivative_property h_matrix_step
      (fun u => (alg_elem_in_bot_over_alg_closed u).trans (h_valuation_bound_6 u)) (fun u => by rw [coeff_complex_height_bound u]; exact hDz u) h_g_ne_zero (h_zeta_prop.trans h_two_le)
    rw [pow_one] at h_card_bound_31
    have bounded_integer_matrix_span := seminorm_sieve_parameter_bounds.amgm_seminorm_bound w (h_matrix_step.mk_step_function_data.support_pair ((s : ℚ), 1))
      ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) (a := k * σ') (by positivity)
    have h_log_height_6 := error_budget_std_hypotheses.discriminant_bound_error_budget_std_hypotheses h_log_height_3 conditional_weight_function (Nat.cast_nonneg _) hKP (h_abs_bound_2 s h_exp_bound_35) bounded_integer_matrix_span
      (defect_term := -sum_st_difference_up_lo e sc.n st + lo * sum_up e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : norm_from_origin (h_matrix_step.mk_step_function_data.support_pair ((s : ℚ), 1)) = norm_from_origin (h_matrix_step.mk_step_function_data.support_pair (0, 1)) := by
      rw [h_matrix_step.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt hps, h_matrix_step.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt perm_valuation_pair]
    rw [← hfeq, err_def]; linarith
  have boolean_component_weight : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st) - 2 * k * ((σ' : ℝ) * sum_st_difference_up_lo e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * sum_up e sc.n st) - err ≤ norm_from_origin ((derivation_structure_standard_etale_charts v).mk_step_function_data.support_pair (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact v_le_bound_expr _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (derivation_structure_standard_etale_charts 0) (coeff_eval_eq 0) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral 0) (hgl 0)
        (by rw [h_eval_vanishes 0]; exact hxd 0)
    · exact v_le_bound_expr _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (derivation_structure_standard_etale_charts 1) (coeff_eval_eq 1) (evaluation_degree_bound_weighted_homogeneity_evaluation_integral 1) (hgl 1)
        (by rw [h_eval_vanishes 1]; exact hxd 1)
  have h_cross_term_2 : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, single_weight_integral_sum sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * norm_from_origin (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) ≤ inner_product_form (D.z u) (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    intro u
    have hc3 := (hC mod_Mprime_lift le_rfl w sc g (quadratic_fourier_bound mod_Mprime_lift (by omega)) (h_pow_le_g mod_Mprime_lift (by omega)) e st m l L q₀ N Q H
      (h_sieve_induction mod_Mprime_lift (by omega)) J (ν u) (diff_helper u)).2.2.1 Z one_point_weighted_sum_probabilistic_independence_bounds B₀ hB₀ (h_norm_sq_bound.trans h_log_card_bound_2)
    rw [pow_one] at hc3
    have h1 := cross_inner_product_approx (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (D.z u)
      (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : inner_product_form (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (D.z u) = inner_product_form (D.z u) (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := inner_symm_normed_cone_structure _ _
    have e2 : inner_product_form (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) =
        (σ' : ℝ) * inner_product_form ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
      rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (norm_nonneg_normed_cone_structure_3 (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, single_weight_integral_sum sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * norm_from_origin (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) ≤ ∑ u, inner_product_form (D.z u) (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, single_weight_integral_sum sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * norm_from_origin (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, single_weight_integral_sum sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * norm_from_origin (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, inner_product_form (D.z u) (B₀.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := Finset.sum_le_sum fun u _ => h_cross_term_2 u
  have hb := error_budget_std_hypotheses.negative_linear_bound h_log_height_3 h_log_sum_bound_3 (by linarith) (norm_nonneg_normed_cone_structure_3 _) h_norm_sq_bound_8 hsum
  have hny : norm_from_origin (matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z))) ≤
      hi * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) + 2 := by
    have h1 := seminorm_sieve_parameter_bounds.norm_le_norm_add_dist w (matrix_step_filtration_foundations.trunc_id_of_bounded R (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)))
      (hi.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z))
    rw [norm_smul_nnreal, Real.coe_toNNReal _ h_ratio_nonneg] at h1
    linarith
  have h_y_pow_ne_zero := error_budget_std_hypotheses.ny_squared_bound h_log_height_3 (norm_nonneg_normed_cone_structure_3 _) hny (norm_nonneg_normed_cone_structure_3 _) norm_sq_bound_7
  have hxn : ∀ v : Fin 2, norm_from_origin (matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := seminorm_sieve_parameter_bounds.norm_le_norm_add_dist w (matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z))
    rw [norm_smul_nnreal, Real.coe_toNNReal _ h_lo_nonneg_2.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)))
    rw [err_def]
    exact error_budget_std_hypotheses.ny_squared_bound h_log_height_3 (norm_nonneg_normed_cone_structure_3 _) (by linarith [hxd v]) (norm_nonneg_normed_cone_structure_3 _) (h_norm_sq_bound_7 _)
  have h_cocycle_clopen : ∀ v : Fin 2, w.A.field_map ℓ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_index e Z)) ⊞₂
      w.A.field_map ℓ (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)) = w.A.field_map ℓ (B₀.top w.A.toadmissible_structure_entropy_decomposition_determinant) := by
    intro v; rw [htop]; exact box_op_join_idempotent e ℓ ((v : ℕ) : ℤ) Z one_point_weighted_sum_probabilistic_independence_bounds
  have h_ratio_in_oval : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h_ratio_nonneg, Real.coe_toNNReal _ h_lo_nonneg_2.le, div_le_iff₀ h_lo_nonneg_2]; linarith
  have epsilon_bound_v2 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_ratio_nonneg
  have h_coe_to_nnreal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2.le
  have key := energy_bound_inductive_step ℓ (by omega) D h_step_filtration derivation_structure_standard_etale_charts hgi hzi h_ev_eq coeff_eval_eq evaluation_degree_bound_weighted_homogeneity_evaluation_integral mul_inv_cancel_2 (Real.toNNReal_pos.mpr h_lo_nonneg_2)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using h_ratio_in_oval) (fun v : Fin 2 => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z))
    (cocycle_coboundary_vanishes w ℓ B₀) h_cocycle_clopen (le_max_right q (2 * R))
    (fun v : Fin 2 => matrix_step_filtration_foundations.trunc_id_of_bounded R (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e ((v : ℕ) : ℤ) Z)))
    (matrix_step_filtration_foundations.trunc_satisfies_bound R _) (fun v => matrix_step_filtration_foundations.trunc_satisfies_bound R _) h_last_map h_place_bound_2 coeff_bound_3 hgl h_eval_vanishes radius_bound h_directed hxd h_kronecker hz hh
    (by rw [epsilon_bound_v2]; exact hinf) (by intro v; rw [h_coe_to_nnreal_2]; exact boolean_component_weight v) (by rw [epsilon_bound_v2, err_def]; linarith)
    (by rw [err_def]; exact h_y_pow_ne_zero) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (conditional_weight_function + nat_seq_to_real_seq + 1)) ≤ c := by linarith
  have habs := seminorm_sieve_parameter_bounds.power_bound_K_times_theta (K := 300 * (100 * (conditional_weight_function + nat_seq_to_real_seq + 1))) (a := cF + 2) (c := c) hcc mf_height_exponent_bound
  push_cast at habs hK
  have commutator_in_r : error_budget_std_hypotheses.single_element k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * error_budget_std_hypotheses.single_element k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) b_pos_x
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * error_budget_std_hypotheses.single_element k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [err_def, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← commutator_in_r]
  calc ∑ v : ZMod ℓ, integrated ℓ D.mk_step_function_data v q ≤ ∑ v : ZMod ℓ, integrated ℓ D.mk_step_function_data v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => z_function_monotone ℓ D.mk_step_function_data v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6
