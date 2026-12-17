module

public import Proofs.product_modulus_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.measure_discrepancy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem outer_measure_subadditivity_finite_independence_outer_measure {κ : Type} [Fintype κ] (A : κ → product_finite_type → Prop) :
    probability_x (fun ω => ∃ j, A j ω) ≤ ∑ j, probability_x (A j) := by
  unfold probability_x
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end additive_combinatorics_sieve.Field.measure_discrepancy_bounds
