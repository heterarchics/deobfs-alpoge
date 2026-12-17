module
public import Proofs.zmod_tuple_bijections
public import Proofs.approximate_covering_bounds
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_main_bound.threshold_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem existence_of_threshold_c0_threshold_existence_2 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ) (C : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : option_int_type,
      matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := is_norm_on_R2 κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound C h_intro_43 N₁ _
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_intro_43.approx_weight_eq]
    have := g.beta_pos_x
    positivity
  set L : ℝ := Real.log (Fintype.card (is_norm_on_R2 κ m → ZMod N₁)) with hessian_def
  have l_pos : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with sigma_def
  have hσ : 1 ≤ σ := by linarith
  have hensel_lift_eq : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with h_det_eq_6
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_det_eq_6, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have h_delta_bound_3 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
  intro X hX
  obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive (Z := X) hX.1 hσ hδ hδ₁ ((entropy_upper_bound_log_card hX.1).trans hensel_lift_eq)
  refine ⟨mk_renaming_perm v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (mk_renaming_perm v)
    refine step_function_threshold_probabilistic_independence_bounds.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have h_threshold_6 : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 h_delta_bound_3
    calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_aeval_eq_submodule h_threshold_6) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (mk_renaming_perm v • ((m : ℝ≥0) • y)) (mk_renaming_perm v • ((m : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)) ≤ (sc.T)⁻¹
    rw [normed_smul_metric_space.dist_smul_nnreal, normed_smul_metric_space.dist_smul_nnreal]
    have h_m_le_delta : ((m : ℝ≥0) : ℝ) * dist y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left h_directed hm0
    have h_m_delta_bound : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [h_det_eq_6, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((mk_renaming_perm v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul h_aeval_eq_submodule (h_m_le_delta.trans h_m_delta_bound) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end spectral_character_approximation.Filter.filter_main_bound.threshold_existence
