module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.bijective_pairing_hypotheses
public import Proofs.pigeonhole_mod_lift
public import Proofs.projection_norm_inequality
public import Proofs.character_sum_smooth_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem sqrt_card_bound (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → grid_function_type)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    y_common_value (zmod_equidistribution_main.lift_to_product_zmod (1 / 2) (fun _ : σ => q₂) Y.y) ≤ C * Real.sqrt ((m + 1) * Fintype.card σ) := by
  refine ⟨0, 2, fun ce _ => ⟨0, fun c _ => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  refine (norm_triangle_and_projection_bounds.projection_norm_leq_original (q' := fun _ : σ => q₂) Y.y).trans ?_
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have eta_le_one : η ≤ 1 / 50 := le_trans H.step.eta_le_s_neg_three (by norm_num)
  have hmn : m ≤ sc.n := by exact_mod_cast H.m_leq_D_n
  have hs0 : 0 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : product_finite_type → Box fun _ : σ => q, uniform_random_variable X
  · obtain ⟨X, hX⟩ := hex
    obtain ⟨ζ, hζ, hN⟩ := Y.Z_satisfies_relation
    rw [y_common_value_witness _ X hX]
    have h1 := norm_triangle_and_projection_bounds.triangle_inequality_norm (Y.y.Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X)
    have h2 := hN X hX
    have h3 := smooth_number_character_sum_bounds.character_sum_squared_bound hT hh H.step.coeff_at_shifted_index eta_le_one hmn H.a_components_have_property ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hc : (Fintype.card σ : ℝ) ≤ (m + 1) * Fintype.card σ := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h5 : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right H.linear_log_cubic_bound (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
            rw [one_mul]
            exact Real.sqrt_le_sqrt hc
    linarith
  · have h0 : y_common_value Y.y = 0 := by
      unfold y_common_value
      rw [dif_neg hex]
    rw [h0]
    positivity

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence
