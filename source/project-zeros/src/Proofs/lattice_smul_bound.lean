module
public import Proofs.uniform_constant_bound
public import Proofs.approximate_covering_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_lattice_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem lattice_smul_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {κ m N C : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hm1 : 1 ≤ m)
    (hC : 8 ≤ C) (h_c_le_theta : (C : ℝ) ≤ Θ) (hϖ : 0 < (ϖ : ℝ)) (hR : (ϖ : ℝ) * Θ ^ C ≤ R)
    (hinj : Function.Injective (lifted_eval 𝓔 N))
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) (log_bound_26 : Real.log N ≤ Θ)
    (h_log_abs_norm : Real.log sc.T ≤ Θ) (v : option_int_type) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_mul_le_mul_6 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have log_bound_15 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_cast_nonneg_4
  have log_nonneg_15 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  obtain ⟨A, ha_def_2⟩ : ∃ A : ℝ, A = (N : ℝ) * Θ ^ m * Θ ^ (2 * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Θ ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ (by linarith)
    rw [ha_def_2]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hR' : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ A + 1 := by
    intro x α
    refine (homogeneous_poly_eval_bound_galois_valuation_analytic_structure x α).trans ?_
    have index_membership : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_c_le_theta m
    have h_card_le_m : (κ : ℝ) * m ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hκ hm (Nat.cast_nonneg _) (by linarith)
    have h_one_le_pow_9 : ((κ : ℝ) * m) ^ C ≤ Θ ^ (2 * C) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_card_le_m C
    have : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ A := by
      rw [ha_def_2]; gcongr
    linarith
  have h1 : (1 : ℝ) ≤ A + 1 := by linarith
  have h_constants_bound : Real.log (3 * (A + 1)) ≤ 4 * Θ ^ 2 := by
    have e1 : 3 * (A + 1) ≤ 6 * A := by linarith
    have e2 : Real.log (3 * (A + 1)) ≤ Real.log (6 * A) := Real.log_le_log (by positivity) e1
    have eval_rename_sum_inr_eq_aeval_map : Real.log (6 * A) = Real.log 6 + Real.log N + m * Real.log Θ + (2 * C : ℕ) * Real.log Θ := by
      rw [ha_def_2, show (6 : ℝ) * (N * Θ ^ m * Θ ^ (2 * C)) = 6 * N * Θ ^ m * Θ ^ (2 * C) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have bounded_rational_projection_from_linear_map : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have bounded_height_and_index_main_implication : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm (by linarith) log_nonneg_15 (by linarith)
    have nonzero_weight_existence_main_implication_chains_2 : ((2 * C : ℕ) : ℝ) * Real.log Θ ≤ (2 * Θ) * Θ := by
      push_cast; exact mul_le_mul (by linarith) (by linarith) log_nonneg_15 (by linarith)
    have h_weight : Θ + 5 ≤ Θ ^ 2 := by nlinarith only [hΘ]
    linarith
  obtain ⟨σ, sigma_def⟩ : ∃ σ : ℝ, σ = 3 * Θ ^ 2 := ⟨_, rfl⟩
  have hσ : 1 ≤ σ := by rw [sigma_def]; nlinarith only [hΘ]
  have h_sigma_8 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ σ ^ 2 := by
    have h_last_bound_3 : 0 ≤ Real.log (3 * (A + 1)) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ Θ * (2 * Θ) * (4 * Θ ^ 2) :=
      mul_le_mul e1 h_constants_bound h_last_bound_3 (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : Θ * (2 * Θ) * (4 * Θ ^ 2) ≤ σ ^ 2 := by rw [sigma_def]; nlinarith only [pow_pos h_cast_nonneg_4 4]
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr valuation_subring_integral
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨δ, h_det_eq_6⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_det_eq_6]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_det_eq_6, div_le_one (by positivity)]; linarith
  have h := spectral_character_approximation.morphism_structure.covering_bound_from_injective_finset (w := w) hinj h1 hR' v (mk_renaming_perm v) hσ h_sigma_8 hδ hδ₁
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  have h_nonneg_cast_2 : (0 : ℝ) ≤ ((mk_renaming_perm v : ℝ≥0) : ℝ) := (mk_renaming_perm v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_det_eq_6]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_main_agr_result : Real.log σ ≤ 2 + 2 * Θ := by
    rw [sigma_def, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast; linarith
  have log_4_le_3 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_nonneg_13 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_nonneg_41 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA' : 1 + Real.log (σ / δ) ≤ 8 * Θ := by rw [hL]; linarith
  have hrange : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have ceiling_quotient_formula : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (8 * Θ) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have degree_formula_local_embedding_approximation : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (8 * Θ)) :=
      mul_le_mul hm ceiling_quotient_formula (by rw [hL]; positivity) (by positivity)
    have unit_shift_lemma : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (8 * Θ))) :=
      mul_le_mul h_aeval_eq_submodule degree_formula_local_embedding_approximation (by rw [hL]; positivity) (by norm_num)
    have pair_four_eq_neg_2 : 4 * (Θ * (20 * σ * (8 * Θ))) = 1920 * Θ ^ 4 := by rw [sigma_def]; ring
    have pair_five_eq_inv : 1920 * Θ ^ 4 ≤ Θ ^ 8 := by
      have : (1920 : ℝ) ≤ Θ ^ 4 := (by norm_num : (1920 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hΘ 4)
      have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
      calc 1920 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right this h4
        _ = Θ ^ 8 := by ring
    have bounded_isotropic_set_cardinality : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have house_pow_le_pow_house : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right house_pow_le_pow_house hϖ.le
      linarith
    linarith
  have h_sum_bound_3 : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_det_eq_6]; field_simp
    rw [this]
    calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * ((sc.T)⁻¹ / 4) ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul_of_nonneg_right h_aeval_eq_submodule (by positivity)
      _ = (sc.T)⁻¹ := by ring
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, step_function_threshold_probabilistic_independence_bounds.mono hu hrange, hd.trans h_sum_bound_3⟩

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_lattice_bounds
