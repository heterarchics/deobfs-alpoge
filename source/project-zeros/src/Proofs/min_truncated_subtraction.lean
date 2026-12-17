module
public import Proofs.zmod_sieve_equidistribution
public import Proofs.weighted_integral_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.sieve_error_lower_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem min_truncated_equals_subtracted {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) (θ : ℝ≥0) :
    energy_difference sc.n a (fun m μ => min (a m μ) θ) =
      weighted_integral_sum_additive_combinatorics_sieve sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.iterative_join.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold energy_difference weighted_integral_sum_additive_combinatorics_sieve
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_integrability_ab := weighted_integral_sum_algebra.integrability_a_b_over_mu hm hm h1 h1 hs m
  have integrability_2 := weighted_integral_sum_algebra.integrability_a_b_over_mu hmb hmb hb1 hb1 hbs m
  have integrability_result := weighted_integral_sum_algebra.integrability_a_b_over_mu hm hmb h1 hb1 hs m
  have alpha_plus_three_le_two_pow_i_two : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := h_integrability_ab.add integrability_2
  have index_type_d_lower_bound_one : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := integrability_result.const_mul 2
  rw [← integral_add h_integrability_ab integrability_2, ← integral_const_mul, ← integral_sub alpha_plus_three_le_two_pow_i_two index_type_d_lower_bound_one]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end spectral_character_approximation.zmod_equidistribution_main.sieve_error_lower_bound
