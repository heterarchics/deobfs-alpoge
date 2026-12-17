module
public import Proofs.cone_max_gaussian_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)}

theorem insert_split {N' : Finset (OnePoint (positive_valuation_set p))} {s : OnePoint (positive_valuation_set p)} (hs : s ∉ N')
    (z : OnePoint (positive_valuation_set p) → M.F) (x : M.F) (ξ : linear_recurrence_and_polynomial_bounds p M) [DecidableEq (OnePoint (positive_valuation_set p))] :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (insert s N') (Function.update z s x) ξ = martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N' z ξ + martingale_type_via_monotone_linear_growth.derivation_image s x ξ := by
  unfold martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', martingale_type_via_monotone_linear_growth.derivation_image w (Function.update z s x w) ξ = ∑ w ∈ N', martingale_type_via_monotone_linear_growth.derivation_image w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
