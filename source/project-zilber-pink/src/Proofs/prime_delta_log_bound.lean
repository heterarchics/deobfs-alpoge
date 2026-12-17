import Proofs.convolution_index_submodularity
import Proofs.valuation_step_approximation

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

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
  intro A y z δ R hδ successor_x frobenius_lift_degree_bound_result hy hz ℓ n hn
  have hy' := (hy.monotone_in_R_step_function_discretization (le_max_left R δ)).step_property_rounds_down_radius hδ
  have hz' := (hz.monotone_in_R_step_function_discretization (le_max_left R δ)).step_property_rounds_down_radius hδ
  have h := merge A hδ (le_max_right R δ) successor_x frobenius_lift_degree_bound_result (hy.monotone_in_R_step_function_discretization (le_max_left R δ))
    (hz.monotone_in_R_step_function_discretization (le_max_left R δ)) (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n)
    (fun mirror_pair_fn => if mirror_pair_fn = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (prime_delta_bound.prime_delta_log_bound ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := valuation_soft_clip_norm.valuation_annihilator_element_zero A ℓ hn
  rw [valuation_soft_clip_norm.eval_integral_formula A ℓ successor_x.1 hn, valuation_soft_clip_norm.eval_integral_formula A ℓ frobenius_lift_degree_bound_result.1 hn,
    valuation_soft_clip_norm.eval_integral_formula A ℓ (successor_x.box frobenius_lift_degree_bound_result).1 hn,
    hy'.integral_equals_finite_sum hδ (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n) top le_rfl,
    hz'.integral_equals_finite_sum hδ (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n) top le_rfl,
    (hy'.box hδ hz').integral_equals_finite_sum hδ (fun S => A.B.prime_eval_at_point ℓ S n) (valuation_soft_clip_norm.b_trivial_submodule_zero A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
