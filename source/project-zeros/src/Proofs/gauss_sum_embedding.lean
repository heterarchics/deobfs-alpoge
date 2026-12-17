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
theorem teichmuller_zero_maps_to_zero : onepoint_embedding_zmodp_to_k (K := K) p (0 : ZMod p) = (0 : K) := by
  simp [onepoint_embedding_zmodp_to_k]
omit [CharP K p] [IsAlgClosed K] in
theorem teichmuller_one_maps_to_one : onepoint_embedding_zmodp_to_k (K := K) p (1 : ZMod p) = (1 : K) := by
  simp [onepoint_embedding_zmodp_to_k]
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_infinity : onepoint_embedding_zmodp_to_k (K := K) p OnePoint.infty = OnePoint.infty := by
  simp [onepoint_embedding_zmodp_to_k]

variable {L : OnePoint K → weight_support_and_adic_conditions M}

open Classical in
theorem measure_eval_at_one (hL : separated_section_structure p L) (e : ℕ) :
    limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  let C : Finset (OnePoint (ZMod p)) :=
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
  have hN : C.map (onepoint_embedding_zmodp_to_k p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [C, Finset.map_insert, teichmuller_zero_maps_to_zero, teichmuller_one_maps_to_one, ring_hom_preserves_infinity]
  have h := sum_scaling_zmod p L (onepoint_embedding_zmodp_to_k p ((1 : ZMod p) : OnePoint (ZMod p))) C e
  rw [(frobenius_lift_fixed_point p e _).1, hN, hL.lift_to_non_T_sigma, teichmuller_one_maps_to_one] at h
  exact h

theorem projection_distance_contraction (hL : separated_section_structure p L) (e : ℕ) (T : triple_complementary_flag M) : dist (T.choose_bounded_ideal_data.mk_step_function_data.support_pair (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → weight_support_and_adic_conditions M := fun v => if v = ((0 : K) : OnePoint K) then T.x₀ else
    if v = OnePoint.infty then T.x' else T.x₁
  have last_component_7 : limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.choose_bounded_ideal_data.mk_step_function_data.support_pair (1, 1) := by
    refine zeta_equals_divisor_eval_general p _ z _ T.choose_bounded_ideal_data ![((0 : K) : OnePoint K), OnePoint.infty, ((1 : K) : OnePoint K)] ?_ ?_ ?_
    · intro v
      simp
      tauto
    · intro v
      fin_cases v <;> simp [triple_complementary_flag.choose_bounded_ideal_data, triple_complementary_flag.threshold_Y_S, matrix_step_function_data_structure.integral_step_def, def_height_bounds_and_constructions_3]
    · intro v
      fin_cases v <;> simp [triple_complementary_flag.choose_bounded_ideal_data, z]
  rw [← last_component_7, ← measure_eval_at_one p hL e]
  refine (sum_dist_le_sum_dist p _ z _ _).trans (le_of_eq ?_)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    measure_eval_at_one p hL e]
  simp only [z, OnePoint.coe_eq_coe, one_ne_zero, OnePoint.infty_ne_coe, OnePoint.coe_ne_infty, ite_true, ite_false]
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
