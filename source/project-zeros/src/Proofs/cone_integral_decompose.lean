module
public import Proofs.cone_sum_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

theorem insert_split {N' : Finset (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} {s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (hs : s ∉ N')
    (z : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → M.F) (x : M.F) (ξ : linear_recurrence_and_polynomial_bounds p M) [DecidableEq (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))] :
    martingale_type_via_monotone_linear_growth.divisibility_relation (insert s N') (Function.update z s x) ξ = martingale_type_via_monotone_linear_growth.divisibility_relation N' z ξ + martingale_type_via_monotone_linear_growth.lipschitz_extension s x ξ := by
  unfold martingale_type_via_monotone_linear_growth.divisibility_relation
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', martingale_type_via_monotone_linear_growth.lipschitz_extension w (Function.update z s x w) ξ = ∑ w ∈ N', martingale_type_via_monotone_linear_growth.lipschitz_extension w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
