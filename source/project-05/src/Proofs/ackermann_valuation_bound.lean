import Proofs.iterated_growth_bound_3
import Proofs.manin_height_bound_2
import Proofs.transcendence_basis_descent
import Proofs.transcendence_basis_algebra
import Proofs.kahler_differential_derivations

namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds

theorem opaque_instance_construction : algebraic_independence_data_height_bound_valuation_framework where
  instance_construction_discriminant_height_main := main_implication_framework.main_implication_chain_4 main_implication_framework.root_valuation_transfer_holds main_implication_framework.polynomial_coefficient_valuation_bound_holds main_implication_framework.critical_point_valuation_existence_derivation_valuation_extension_3
  closure := main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_3
  dual := derivation_logarithmic_matrix.dual_exists_main
  monic := algebraic_independence_bounding.Field.field_prop_lift_preserves_minimal_polynomial
  count := chart_data_matrix_quadratic_forms.bad_place_height_formula_main_result
  trdeg := opaque_transcendence_basis_descent
  basis := property_v_derivations_basis_kahler_differential_scheme_theory_3
  evaluation := main_result_103

theorem structure_properties (p : composite_hypothesis_structure_bivariate_transcendence_valuation) : equal_sums_powers_main :=
  final_composite_result distance_completeness.pole_instance ackermann_growth_bounds_2.pole_instance derivation_valuation_main.seq_elem distance_completeness.step_family distance_completeness.geometric_height_bound_statements.instance_with_property opaque_instance_construction p
    convergent_sequence_result def_convergent_sequence_b_holds

theorem iterated_triple_composition_bounded_by_ackermann_17 (g : ℕ) : iterated_triple_composition_a g ≤ ack 17 (g + 5) := ackermann_growth_bounds_2.iterate_bound_by_ackermann_ackermann_growth_bounds_5 3 g

theorem element_from_collection_is_good {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : height_bound_counting_lift.valuation_subring_divisibility_condition P m k u f) (i : Fin N) : valuation_ring_condition_height_bound_valuation_framework P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem pair_property_implies_good {P : Pair} {m k : ℕ} {f : P.K} (h : P.decomposition_property m k f) :
    valuation_ring_condition_height_bound_valuation_framework P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := height_bound_counting_lift.main_theorem_7 P m k 1 (fun _ => f) fun _ => h
  element_from_collection_is_good hu 0

end bounded_height_framework.height_bound_valuation_framework
