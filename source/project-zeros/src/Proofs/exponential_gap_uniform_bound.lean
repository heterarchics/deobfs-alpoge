module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile
public import Proofs.main_existence_framework
public import Proofs.projection_norm_inequality
public import Proofs.character_sum_smooth_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem exponential_gap_condition {r : ℕ} {η : ℝ} (hη : 0 < η) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (capped_linear_profile r g l).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) := by
  refine ⟨fun k i j hij => ?_, fun j k => capped_linear_profile_bounded_by_one r g l j k, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · show capped_linear_profile r g l j k ≤ capped_linear_profile r g l i k
    unfold capped_linear_profile
    by_cases h1 : j < g k
    · have h2 : i < g k := lt_of_le_of_lt hij h1
      rw [if_pos h1, if_pos h2]
      apply Real.toNNReal_le_toNNReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have h_deriv_on_ratfunc : max 0 ((l : ℝ) + i + 1 - g k) ≤ max 0 ((l : ℝ) + j + 1 - g k) :=
        max_le_max le_rfl (by linarith)
      linarith
    · rw [if_neg h1]
      exact zero_le
  · show capped_linear_profile r g l j k = 0
    unfold capped_linear_profile
    split_ifs
    · rw [Real.toNNReal_eq_zero]
      have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have h_deriv_on_ratfunc := le_max_left 0 ((l : ℝ) + j + 1 - g k)
      exact div_nonpos_iff.2 (Or.inr ⟨by linarith, Nat.cast_nonneg r⟩)
    · rfl
  · have h_partition_prop_3 : j < g k := by
      by_contra h_partition_prop_3
      apply kernel_nonzero_2
      unfold capped_linear_profile
      rw [if_neg h_partition_prop_3]
    have hgk : g k ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hg k hgk
    have transition_matrix_existence : 0 ≤ k := by
      by_contra hk
      push_neg at hk
      have h_eta_identity : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hη
      have := Real.exp_lt_exp.2 h_eta_identity
      rw [Real.exp_zero] at this
      linarith
    refine ⟨transition_matrix_existence, ?_⟩
    have nonvanishing_log_representation : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      have := Real.log_le_log (Real.exp_pos _) hhi
      rwa [Real.log_exp] at this
    have h_log_bound_68 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have exists_compatible_beta : (k : ℝ) < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    unfold subexponential_matrix.log_threshold_exponent
    exact Int.cast_lt.mp (lt_of_lt_of_le exists_compatible_beta (Int.le_ceil _))

theorem sqrt_card_bound (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    y_common_value (scaled_box_rescaling q₁ Y.y) ≤ C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
  obtain ⟨h_threshold, hce⟩ := main_existence_theorem_main_existence_framework_3_2 hH
  refine ⟨h_threshold, 12, fun ce h_goal => ?_⟩
  obtain ⟨c₀, hc⟩ := hce ce h_goal
  refine ⟨c₀, fun c hc₀ => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  obtain ⟨ζ, hζ, hN⟩ := hc c hc₀ Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have eta_le_one : η ≤ 1 / 50 := le_trans H.eta_bound_7 (by norm_num)
  have hrn : r ≤ sc.n := by exact_mod_cast H.r_le
  have hs0 : 0 ≤ Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : product_finite_type → Box fun _ : σ₀ × Fin (r + 1) => q, uniform_random_variable X
  · obtain ⟨X, hX⟩ := hex
    rw [y_common_value_witness _ X hX]
    have h1 := norm_triangle_and_projection_bounds.triangle_inequality_norm ((scaled_box_rescaling q₁ Y.y).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y X)
    have h2 := hN X hX
    have h3 := smooth_number_character_sum_bounds.character_sum_squared_bound hT hh H.h_eta_pos_4 eta_le_one hrn
      (fun α => exponential_gap_condition H.h_eta_pos_4 (g α.1) (H.depth.2 α.1) α.2) ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ 1 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      exact Real.rpow_le_one_of_one_le_of_nonpos hT (by rw [neg_nonpos]; positivity)
    have hcM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ ((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1)) := by
      have : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have b_mem_m := Real.sqrt_le_sqrt hcM
    have h_sqrt_nonneg_10 : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
    have h5 : (10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) ≤
        11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
      have reduction_coordinate_height_dichotomy : 10 * e + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ 11 := by linarith [H.linear_log_cubic_bound]
      calc (10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
          ≤ 11 * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy h_sqrt_nonneg_10
        _ ≤ 11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by linarith
    linarith
  · have h0 : y_common_value (scaled_box_rescaling q₁ Y.y) = 0 := by
      unfold y_common_value
      rw [dif_neg hex]
    rw [h0]
    positivity

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
