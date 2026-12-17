module
public import Proofs.step_count_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem omega_construction_from_constraints (hN : large_params_struct h η β r k₀) {ω : grid_function_type} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ sieve_construction_estimates.op_a r η k₀ i j k)
    (hoff : ∀ j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → ω j k = 0) : ω.valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.h_r_ge_one_2
  have hη := hN.h_eta_pos_4
  have padic_val_bound : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, padic_val_bound, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have iterated_ratio_eq_g : ¬ j < r := by omega
    unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    split_ifs <;> simp_all
  · have hb : sieve_construction_estimates.exp_in_range_condition η k := by
      by_contra hh
      exact kernel_nonzero_2 (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have h_k_pos : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have transition_matrix_existence : (0 : ℤ) < k := by exact_mod_cast h_k_pos
    refine ⟨le_trans hN.k_nonpositive transition_matrix_existence.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold log_two_over_eta_ceil
    exact Int.lt_ceil.mpr h4

end spectral_character_approximation.main_sieve_estimate
