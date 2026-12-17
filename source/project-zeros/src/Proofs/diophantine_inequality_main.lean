module
public import Proofs.quadratic_sieve_bounds
public import Proofs.energy_bound_induction
public import Proofs.quadratic_bound_estimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

set_option maxHeartbeats 800000 in
theorem main_diophantine_inequality_diophantine_approximation_bounds_10 (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st - 2 * k * σ' * sum_st_difference_up_lo e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨param_bound, hU⟩ := main_estimate_with_parameters hS 1
  obtain ⟨supported_by_K_only, hL⟩ := spectral_character_approximation.global_zeta_properties.security_energy_estimates.main_security_bound hS 1
  refine ⟨param_bound + supported_by_K_only + 20, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton lo hi hsupp
    h_weighted_sum_eq hlh Θ h_m_le_theta hQ h_sep beta_in_t J k ν hν k_at_least_three h_length_bound_2 diff_helper h_nonneg_12 σ' hσ1 h_lo_bound_2 h_last_arg hΛ Z one_point_weighted_sum_probabilistic_independence_bounds D h_valuation_bound_6 coproduct_pair_prop hDz p hp => ?_⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_sigma_exists : (0 : ℝ) < σ' := by linarith
  have h_nonzero_eval : (0 : ℝ≥0) < σ' := by exact_mod_cast h_sigma_exists
  have two_k_le_38kq : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have h_ratio_nonneg : 0 ≤ hi := by linarith
  obtain ⟨mf_height_exponent_bound, n_le_theta⟩ := auxiliary_inequalities.logarithmic_threshold_lower_bound (c := c) (by omega) hR beta_in_t h_sep
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, c_le_sq⟩ := bounds_diophantine_approximation_bounds_10 sc.n st hlo hsupp h_weighted_sum_eq h_set_eq_singleton.le_one
  have main_theorem_assembly_3 := lower_bound_on_weighted_sum_diophantine_approximation_bounds_10 e sc.n st hlo h_ratio_nonneg hsupp h_set_eq_singleton.le_one
  obtain ⟨hR1, valuation_compat⟩ := coproduct_pair_prop ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have implication_chain_2 : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_sigma_exists]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) N
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have h_pow_bound_43 : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have almost_every : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton J (ν v) (diff_helper v) _ implication_chain_2).2 Z one_point_weighted_sum_probabilistic_independence_bounds
    have h := auxiliary_inequalities.scaled_element_close h_nonzero_eval hx hxd
    rw [h_pow_bound_43] at h
    exact h
  have h_card_bound_6 : ∀ v, (σ' • (z v).Y Z).step_mean = 0 := fun v => by
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (z v).mean Z one_point_weighted_sum_probabilistic_independence_bounds, mul_zero]
  set D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k := matrix_word_data.construct_approximating_family hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [h_valuation_bound_6 v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', matrix_word_data.construct_approximating_family, build_diophantine_approx_data, matrix_word_data.matrix_from_fin3, foldr_update, matrix_map_int_to_ring]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with hq0_def
  have zero_character_bounded_denominator : q0 ≠ 0 := by simp [hq0_def]
  have dist_z_bound : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact almost_every v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.mk_step_function_data.support_pair q0) (D'.mk_step_function_data.support_pair q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.mk_step_function_data.support_pair q0) (D'.mk_step_function_data.support_pair q0) ≤ ∑ v, dist (D.z v) (D'.z v) := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' hg q0 zero_character_bounded_denominator
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => dist_z_bound v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_mean_bound_4 : |(D'.mk_step_function_data.support_pair q0).step_mean| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.equals_sum zero_character_bounded_denominator]
    calc |∑ v, (D'.z v).step_mean| ≤ ∑ v, |(D'.z v).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm (D'.z v) (σ' • (z v).Y Z)
          rw [h_card_bound_6 v, sub_zero] at h
          have h2 := almost_every v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds ν (0, 1) := ⟨by simp, fun v => by simpa using h_nonneg_12 v⟩
  have h_hom_bound := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton lo hi hsupp h_weighted_sum_eq hlh J ν hν k_at_least_three h_length_bound_2 diff_helper
    σ' hσ1 h_lo_bound_2 h_last_arg hΛ R hR1 valuation_compat 0 existence_special_eigenvector (by norm_num; linarith [h_set_eq_singleton.H_at_least_one]) Θ hQ Z one_point_weighted_sum_probabilistic_independence_bounds
  set a := norm_from_origin ((matrix_word_data.to_multilinear_map hν (0, 1) σ' R z).Y Z) with a_norm_sq
  have ha0 : 0 ≤ a := norm_nonneg_normed_cone_structure_3 _
  have h_zero_ne_k : (k : ℝ) ≠ 0 := transition_matrix_existence.ne'
  have sigma_nonzero : (σ' : ℝ) ≠ 0 := h_sigma_exists.ne'
  have h_val_ideal : norm_from_origin (D'.mk_step_function_data.support_pair q0).is_rat_of = (k : ℝ) * σ' * a := by
    have hY : (matrix_word_data.to_multilinear_map hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.mk_step_function_data.support_pair q0).is_rat_of := rfl
    rw [a_norm_sq, hY, normed_smul_metric_space.norm_smul_nnreal]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with h_s_def
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt h_sigma_exists.le).symm
  have hs1 : 1 ≤ s := by rw [h_s_def]; exact Real.one_le_sqrt.mpr h_sigma_fst
  have hs0 : 0 < s := by linarith
  have h_a2_le_sum_bound : a ^ 2 ≤ sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := h_hom_bound
  have h_pow_le_35 : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st - 2 * k * σ' * sum_st_difference_up_lo e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left h_a2_le_sum_bound (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (sum_st_diagonal sc.n st - 2 * sum_st_difference_up_lo e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * sum_st_diagonal sc.n st - 2 * k * σ' * sum_st_difference_up_lo e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have h_f_eq_enreal : norm_from_origin (D.mk_step_function_data.support_pair p) = norm_from_origin (D.mk_step_function_data.support_pair q0) := by
    rw [D.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt hp, D.mk_step_function_data.norm_of_nonzero_pair_eq_sqrt zero_character_bounded_denominator]
  have hA : norm_from_origin (D'.mk_step_function_data.support_pair q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D'.mk_step_function_data.support_pair q0)
    rw [h_val_ideal] at h
    have h1 : (D'.mk_step_function_data.support_pair q0).step_mean ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (h_step_mean_bound_4.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply auxiliary_inequalities.square_leq_implies_leq (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : norm_from_origin (D.mk_step_function_data.support_pair p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.mk_step_function_data.support_pair q0) (D'.mk_step_function_data.support_pair q0) 0
    have e1 : norm_from_origin (D.mk_step_function_data.support_pair q0) = dist (D.mk_step_function_data.support_pair q0) 0 := rfl
    have e2 : norm_from_origin (D'.mk_step_function_data.support_pair q0) = dist (D'.mk_step_function_data.support_pair q0) 0 := rfl
    have h_indep_family_2 : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left h_sigma_exists.le valuation_subring_integral (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left h_indep_family_2 transition_matrix_existence.le]
  have l_pos : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have complexification_tensor_lift : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h_tendsto_zero_3 : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := auxiliary_inequalities.quadratic_bound_on_a two_k_le_38kq h_sigma_fst hs0.le h_tendsto_zero_3 analytic_approx hM1 hPl (Nat.cast_nonneg _) n_le_theta (Nat.cast_nonneg _) mf_height_exponent_bound hc0
    l_pos complexification_tensor_lift c_le_sq main_theorem_assembly_3 h_ratio_nonneg h_last_arg ha0 h_pow_le_35
  have hfin := auxiliary_inequalities.quadratic_bound_on_F transition_matrix_existence.le hss hs1 analytic_approx hM1 hPl (Nat.cast_nonneg _) n_le_theta (Nat.cast_nonneg _) mf_height_exponent_bound hc0 l_pos complexification_tensor_lift
    rfl (auxiliary_inequalities.polynomial_exponential_bound_auxiliary_inequalities (by omega) mf_height_exponent_bound) (norm_nonneg_normed_cone_structure_3 _) hF hab h_pow_le_35
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add h_sigma_exists, Real.rpow_one, h_s_def,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc norm_from_origin (D.mk_step_function_data.support_pair p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6
