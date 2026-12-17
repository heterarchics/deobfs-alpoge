import Proofs.witt_vector_frobenius_7

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

def torsion_point_condition (O : witt_vector_limit_structure X) (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | condition_at_index 1 0 N} y ∧
    (y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0)) = O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0))

def permutation_action_condition (g : transfer_structure_congruence p m) (i : ℕ) : Prop := ∀ l, g.1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap 0 i l)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
