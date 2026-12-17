import Proofs.convolution_index_submodularity
import Proofs.valuation_step_approximation

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace prime_delta_bound

theorem prime_delta_log_bound (ℓ mirror_pair_fn : Nat.Primes) :
    |(if mirror_pair_fn = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log mirror_pair_fn := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end prime_delta_bound

theorem merge_sup_implies_property (merge : index_well_definedness) (sup : matrix_valuation_lattice_height.submodular_inequality_b) : prime_delta_bound := by
  classical
  intro A y z δ R hδ fin_rank_congruence weighted_homogeneous_sum_height_bounds hy hz ℓ n hn
  have hy' := (hy.delta_bounded_monotone (le_max_left R δ)).delta_bounded_round_down hδ
  have hz' := (hz.delta_bounded_monotone (le_max_left R δ)).delta_bounded_round_down hδ
  have h := merge A hδ (le_max_right R δ) fin_rank_congruence weighted_homogeneous_sum_height_bounds (hy.delta_bounded_monotone (le_max_left R δ))
    (hz.delta_bounded_monotone (le_max_left R δ)) (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n)
    (fun mirror_pair_fn => if mirror_pair_fn = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (prime_delta_bound.prime_delta_log_bound ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := valuation_soft_clip_norm.valuation_annihilator_element_zero A ℓ hn
  rw [valuation_soft_clip_norm.b_equals_integral_of_step_range A ℓ fin_rank_congruence.1 hn, valuation_soft_clip_norm.b_equals_integral_of_step_range A ℓ weighted_homogeneous_sum_height_bounds.1 hn,
    valuation_soft_clip_norm.b_equals_integral_of_step_range A ℓ (fin_rank_congruence.box weighted_homogeneous_sum_height_bounds).1 hn,
    hy'.integral_discretization hδ (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n) top le_rfl,
    hz'.integral_discretization hδ (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n) top le_rfl,
    (hy'.box hδ hz').integral_discretization hδ (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
