module

public import Proofs.root_congruence_independence
public import Proofs.measurable_selection_countable
public import Proofs.weighted_valuation_bounds_2
public import Proofs.separation_quotient_norm
public import Proofs.minkowski_variance_bounds
public import Proofs.probabilistic_independence_bounds_3
public import Proofs.ultrafilter_limit_independence_2
public import Proofs.weighted_depth_bounds
public import Proofs.ultrafilter_height_convergence
public import Proofs.place_type_minkowski
public import Proofs.tensor_table_approximation
public import Proofs.empty_module_12

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

def mirror_pair_structure.construct_triple_from_structure {R : ultrafilter_growth_data} (S : mirror_pair_structure R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements c)) :
    main_structure_measure_minkowski_constructions R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { tocone_framework := S.choose_bounded_ideal_data
    C_expression := S.C_expression hn
    good := S.lift_preserves_property_probabilistic_independence_bounds hn
    defect_bound_inequality := S.at_5
    S := S.separable_element
    size_triangle_inequality_bounded_linear_combination_extremality := S.triple_limit_lipschitz
    pair_interaction_sum := S.pair_interaction_sum
    valuation_weight_function_infinite_case := S.valuation_weight_function_infinite_case a c
    power_factorization_of := S.power_factorization_of
    zero_depth_implies_zero := S.zero_depth_implies_zero
    depth_scaling_identity := S.depth_scaling_identity hac hc
    lipschitz_bound_witness_weighted_valuation := S.lipschitz_bound_witness_weighted_valuation
    derivation_approximation_framework := S.bottom_le_lie_ideal h hc
    κ₁ := S.κ₁
    main_inequality_bound_witness_weighted_valuation := S.main_inequality_bound_witness_weighted_valuation hn }

end entropy_decomposition_determinant.measure_minkowski_constructions
