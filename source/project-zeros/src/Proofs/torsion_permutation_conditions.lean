module

public import Proofs.witt_vector_frobenius
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

def torsion_point_condition (O : witt_vector_limit_structure X) (v : witt_vector_finsupp p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | condition_at_index 1 0 N} y ∧
    (y ⊞₂ X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) (m + 1 - j))) ⊞₂ X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0)) = O.pt ((p : witt_vector_over_Zp p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))

def permutation_action_condition (g : transfer_structure_congruence p m) (i : ℕ) : Prop := ∀ l, g.1 (single_finsupp_probabilistic_independence_bounds l) = single_finsupp_probabilistic_independence_bounds (Equiv.swap 0 i l)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
