module
public import Proofs.additive_combinatorics_sieve_3
public import Proofs.tiling_parameter_sequence
public import Proofs.sieve_weight_positivity
public import Proofs.antitone_integral_sandwich
public import Proofs.geometric_sum_coeff_bounds
public import Proofs.additive_combinatorics_sieve_15
public import Proofs.weight_perturbation_bounds
public import Proofs.antitone_gamma_e_bound
public import Proofs.bounded_sum_collapse
import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.CoefficientData additive_combinatorics_sieve.geometric_sum_coefficient_bounds

theorem Parameters.interval_index_unique_additive_combinatorics_sieve (g : Parameters) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.scaled_indicator i) (hj : μ ∈ g.scaled_indicator j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.scaled_indicator i → μ ∈ g.scaled_indicator j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.h_eta_pos_3.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos_x.le
    simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem Parameters.eigenvalue_exceeds_beta (g : Parameters) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.scaled_indicator i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.h_eta_pos_3.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp h0)
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem Parameters.eigenvalue_upper_bound_exp (g : Parameters) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.scaled_indicator i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.h_eta_pos_3.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos_x.le
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace flat_sequence
variable {g : Parameters} {L : ℕ} (t : flat_sequence g L)

theorem counting_function_le_one (j d : ℕ) (μ : ℝ) : t.truncated_indicator_sum j d μ ≤ 1 := by
  unfold flat_sequence.truncated_indicator_sum
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.scaled_indicator i
  · obtain ⟨i₀, hi₀, h_is_integral_9⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, h_is_integral_9]
      · exact zero_le_one
    · intro b _ kernel_nonzero
      have hb : μ ∉ g.scaled_indicator b := fun h => kernel_nonzero (g.interval_index_unique_additive_combinatorics_sieve h h_is_integral_9)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem index_le_n (i : ℕ) : t.min_remainder i ≤ t.n := by
  unfold flat_sequence.min_remainder flat_sequence.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem holds_for_large_n (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : decreasing_truncated_sequence_prop n (t.truncated_indicator_sum j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.counting_function_le_one j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold flat_sequence.truncated_indicator_sum
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.min_remainder i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold Parameters.scaled_indicator; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold flat_sequence.truncated_indicator_sum
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.min_remainder i
    · have h2 : d < t.min_remainder i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [flat_sequence.truncated_indicator_sum, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.min_remainder i := by have := t.index_le_n i; omega
    simp [this]

end flat_sequence

theorem le_m {m : ℕ} (hm : 4 ≤ m) : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by
  unfold four_times_b_plus_one m_div_four_minus_one
  omega

theorem vanishes_large_index_additive_combinatorics_sieve {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (h_wd_eq : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : sieve_sum_expression m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact sieve_sum_vanishes_for_small_mu h_wd_eq hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr h_wd_eq)
    have hw : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by exact_mod_cast le_m hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have exp_inv_level_two : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h_bit_decode_eq : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := vanishes_large_index_depth_threshold_counting hμ0 h_bit_decode_eq
    have h1 := sieve_sum_bounded_by_rescaled_weighted_log_sum m k h_wd_eq hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (sieve_sum_expression_nonneg m k wd r μ i)

theorem for_scaled_function {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (h_wd_eq : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    decreasing_truncated_sequence_prop (2 * m) fun i μ => (orbit_set_def A a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))).toNNReal := by
  have sym_implies : 0 < six_log_four_b_plus_one (m_div_four_minus_one m) := antitone_integral_sandwich_2.six_log_four_b_plus_one_positive (by unfold m_div_four_minus_one; omega)
  apply summable_dominated_sequence (g := fun μ i => orbit_set_def A a (sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m))) (C := 1)
  · intro i
    exact measurable_geometric_sum_coefficient_bounds A a ((sieve_sum_expression_measurable_in_mu m k wd r i).div_const _)
  · intro i μ
    exact bounded_by_one_step_function_integral_and_exponential_bounds A a _
  · intro μ i
    have h := sieve_sum_expression_antitone_in_mu m k wd r μ (Nat.le_succ i)
    have h' : sieve_sum_expression m k wd r μ (i + 1) / six_log_four_b_plus_one (m_div_four_minus_one m) ≤
        sieve_sum_expression m k wd r μ i / six_log_four_b_plus_one (m_div_four_minus_one m) := div_le_div_of_nonneg_right h sym_implies.le
    unfold orbit_set_def
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [vanishes_large_index_additive_combinatorics_sieve (by omega) h_wd_eq hr hk hi, zero_div, at_zero_smooth_weight_sieve]

theorem for_measurable_composition (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    decreasing_truncated_sequence_prop 1 (zero_or_gamma_selector fun μ => (orbit_set_def A α (φ μ)).toNNReal) :=
  bounded_measurable_integrable_additive_combinatorics_sieve (measurable_geometric_sum_coefficient_bounds A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using bounded_by_one_step_function_integral_and_exponential_bounds A α (φ μ)⟩

section row_op_closed_property
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end row_op_closed_property

end additive_combinatorics_sieve
