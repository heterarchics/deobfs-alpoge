module
public import Proofs.uniform_constant_bound
public import Proofs.approximate_covering_bounds
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_lattice_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem smoothness_and_approximation_existence {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {κ m modulus_exponent_shifted C : ℕ} [NeZero modulus_exponent_shifted] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (h_log_le_theta : Real.log modulus_exponent_shifted ≤ Θ) (h_log_abs_norm : Real.log sc.T ≤ Θ) :
    (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (matrix_word_data.perturbed_element_construction (dimension_gap m 0 v) id
        (make_filter_object (w := w) 0 v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) 0 v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have type_nonempty : sc.T ≠ 0 := valuation_subring_integral.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr valuation_subring_integral
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have busemann_bundle_factor : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : product_finite_type → lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted, uniform_random_variable X → entropy_decomposition_determinant.probabilistic_independence_bounds.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) = modulus_exponent_shifted ^ κ := by
      simp [lifted_state, is_norm_on_R2, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ modulus_exponent_shifted := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus_exponent_shifted)
    have h_last_bound_3 : 0 ≤ Real.log modulus_exponent_shifted := Real.log_nonneg hN1
    calc entropy_decomposition_determinant.probabilistic_independence_bounds.H X ≤ Real.log (Fintype.card (lifted_state ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)) :=
          entropy_upper_bound_log_card hX.1
      _ = κ * Real.log modulus_exponent_shifted := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ h_log_le_theta h_last_bound_3 h_cast_nonneg_4
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, h_det_eq_6⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have h4_neg_u : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [h_det_eq_6]; exact div_pos he0 h4_neg_u
  have delta_in_t : δ ≤ (sc.T)⁻¹ := by
    rw [h_det_eq_6]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := delta_in_t.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_m_le_delta : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [h_det_eq_6, mul_div_assoc', div_le_div_iff₀ h4_neg_u (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [h_det_eq_6]; field_simp
    rw [this, Real.log_div (mul_pos busemann_bundle_factor h4_neg_u).ne' he0.ne', Real.log_mul busemann_bundle_factor.ne' h4_neg_u.ne', Real.log_inv]
    ring
  have h_log_le_theta_3 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos busemann_bundle_factor
  have log_4_le_3 : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos h4_neg_u
  have h_poly_coeff_nonneg : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) h_poly_coeff_nonneg
  have r_le_bound : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have theta_pow_bound : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have house_pow_le_pow_house : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right house_pow_le_pow_house hϖ.le
    linarith
  have h_pow_ineq_9 : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg h_cast_nonneg_4 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) 0 v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)))
      ((mk_renaming_perm v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((mk_renaming_perm v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    spectral_character_approximation.morphism_structure.smul_bounded_existence (w := w) (m := 0) v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted) (mk_renaming_perm v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
    have hρ : ((dimension_gap m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [dimension_gap]
    obtain ⟨u₀, h_u0_le_u, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (mk_renaming_perm v) • ((dimension_gap m 0 v) • y), ?_, ?_⟩
    · refine (h_u0_le_u.box ((hy.range.smul (dimension_gap m 0 v)).smul (mk_renaming_perm v))).mono ?_
      have k : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (((dimension_gap m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul h_aeval_eq_submodule (mul_le_mul (hρ.trans hm) r_le_bound hr0 h_cast_nonneg_4) (mul_nonneg (dimension_gap m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((mk_renaming_perm v) • ((make_filter_object (w := w) 0 v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)).Y X ⊞₂
          (dimension_gap m 0 v) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o))) ≤ _
      rw [normed_smul_metric_space.smul_dist_add]
      refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
      have e1 : dist u₀ ((mk_renaming_perm v) • (make_filter_object (w := w) 0 v (lifted_eval ({0} : Finset (is_norm_on_R2 κ 0 → ℤ)) modulus_exponent_shifted)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((mk_renaming_perm v) • ((dimension_gap m 0 v) • y)) ((mk_renaming_perm v) • ((dimension_gap m 0 v) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o))) ≤
          ((mk_renaming_perm v : ℝ≥0) : ℝ) * (((dimension_gap m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_directed (dimension_gap m 0 v).2) (mk_renaming_perm v).2
      have k : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (((dimension_gap m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul h_aeval_eq_submodule (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (dimension_gap m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ _
      rw [normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_one, one_mul]
      exact h_directed.trans delta_in_t

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_lattice_bounds
