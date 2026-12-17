module

public import Proofs.frobenius_collinearity
public import Proofs.sieve_step_integrability

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_zero_in_zmod : onepoint_embedding_zmodp_to_k (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_one_in_zmod : onepoint_embedding_zmodp_to_k (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_infinity : onepoint_embedding_zmodp_to_k (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → weight_support_and_adic_conditions M}

open Classical in
theorem scaled_measure_at_one (hL : separated_frobenius_compatible p L) (e : ℕ) :
    limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (onepoint_embedding_zmodp_to_k p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, ring_hom_preserves_zero_in_zmod, ring_hom_preserves_one_in_zmod, ring_hom_preserves_infinity]
  have h := agg_scaled_by_prime_power_zmod p L (onepoint_embedding_zmodp_to_k p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(frobenius_fixed_point_probabilistic_independence_bounds p e _).1, nodes, hL.lift_to_non_T_sigma, ring_hom_preserves_one_in_zmod] at h

theorem dist_le_of_map (hL : separated_frobenius_compatible p L) (e : ℕ) (T : triple_complementary_flag M) : dist (T.subtype_structure_instance.mk_step_function_data.support_pair (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → weight_support_and_adic_conditions M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : limit_of_frobenius_twists p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.subtype_structure_instance.mk_step_function_data.support_pair (1, 1) := by
    refine eq_of_divisor_data_no_bound p _ z _ T.subtype_structure_instance ![(0 : K), OnePoint.infty, (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [matrix_step_function_data_structure.linear_2, triple_complementary_flag.subtype_structure_instance, triple_complementary_flag.sl3_generators, embed_pair_at_index]
    · fin_cases v <;> simp [triple_complementary_flag.subtype_structure_instance, z]
  rw [← fib]
  conv_lhs => rw [← scaled_measure_at_one p hL e]
  refine (dist_agg_le_sum_dist p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
