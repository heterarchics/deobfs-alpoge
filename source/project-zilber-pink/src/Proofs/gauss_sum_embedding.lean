module
public import Proofs.separated_section
public import Proofs.scaled_filtration_estimates

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem embed_zero_teichmuller_lift_aggregation : proportional_entries_from (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [proportional_entries_from]
omit [CharP K p] [IsAlgClosed K] in
theorem embed_one_teichmuller_lift_aggregation : proportional_entries_from (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [proportional_entries_from]
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_infinity : proportional_entries_from (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [proportional_entries_from]

variable {L : OnePoint K → filtration_structure_filtration_weight_decomposition M}

open Classical in
theorem measure_eval_at_one (hL : separated_section_structure p L) (e : ℕ) :
    limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (proportional_entries_from p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, embed_zero_teichmuller_lift_aggregation, embed_one_teichmuller_lift_aggregation, ring_hom_preserves_infinity]
  have h := sum_scaling_zmod p L (proportional_entries_from p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(frobenius_lift_fixed_point p e _).1, hN, hL.lift_to_non_T_sigma, embed_one_teichmuller_lift_aggregation] at h
  exact h

theorem distance_bound_via_approximation_data_sieve_approximation_bounds_2 (hL : separated_section_structure p L) (e : ℕ) (T : triple_complementary_flag M) : dist (T.choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → filtration_structure_filtration_weight_decomposition M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have last_component_5 : limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set (1, 1) := by
    refine zeta_equals_divisor_eval_general p _ z _ T.choose_bounded_ideal_data ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [triple_complementary_flag.choose_bounded_ideal_data, triple_complementary_flag.onepoint_image_finset_probabilistic_independence_bounds, matrix_step_function_data_structure.linear_combination_of_evaluations, scaled_y0]
    · intro v
      fin_cases v <;> simp [triple_complementary_flag.choose_bounded_ideal_data, z]
  rw [← last_component_5, ← measure_eval_at_one p hL e]
  refine (sum_dist_le_sum_dist p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    measure_eval_at_one p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
