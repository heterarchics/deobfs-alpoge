module
public import Proofs.box_coordinate_ops
public import Proofs.coordinate_dependence_reindex
public import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem entropy_upper_bound_binary {X : product_finite_type → Bool} (hX : Loc X) {p : ℝ} (hp : probability_x (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have zero_character_bounded_denominator : 0 ≤ probability_x (fun o => X o = true) := independent_family_measure.nonneg_modular_update_probability _
  have hp0 : 0 ≤ p := zero_character_bounded_denominator.trans hp
  have hf := entropy_bound_by_cardinality hX false
  have hcg : (probability_x fun ω => X ω ≠ false) = probability_x (fun o => X o = true) := independent_family_measure.probability_congr fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (probability_x fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨zero_character_bounded_denominator, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have linear_le_tower := Real.log_two_lt_d9
  have h_log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_diag_neq_p : 0 < 1 - p := by linarith
  have h_binomial_expansion : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self h_diag_neq_p.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have norm_inv_two_rat_le_one : (probability_x fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp h_log_two_pos.le, mul_le_mul_of_nonneg_left linear_le_tower.le hp0]
  linarith

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds
