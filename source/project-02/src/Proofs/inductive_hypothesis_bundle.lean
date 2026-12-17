import Proofs.finite_place_valuation_lemma
import Proofs.ackermann_bounds_proof
import Proofs.subalgebra_extension_bundle
import Proofs.jacobian_chart_bundle
import Proofs.explicit_height_bound
import Proofs.bounded_growth_ackermann
import Proofs.heights_main_conjunction
import Proofs.finite_place_height_bound
import Proofs.genus_bound_extension

namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2

def inductive_hypothesis_bundle_field_extension_valuation : Prop := ∀ s : ℕ,
  (∀ n ≤ s, root_separation_bound_statement n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → main_bound_statement g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      height_bound_property_field_extension_valuation g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    pair_bound_statement g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ extension_character_bound_statement g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def inductive_step_property_field_extension_valuation : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  uniform_height_bound_field_extension_valuation_2 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

def combined_inductive_property : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → height_inequality_property_field_extension_valuation 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → height_inequality_property_field_extension_valuation g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)

theorem inductive_hypothesis_from_geometric_data (line : all_bounds_with_ackermann_constants) (point : integral_covering_and_lifting.explicit_height_bound_integral_covering_and_lifting) (pair : bounded_growth_with_ackermann) :
    inductive_hypothesis_bundle_field_extension_valuation := fun s =>
  ⟨fun n le => epsilon_enlargement extend_nnreal_function conclusion_bundle_theorem adelic_structure.main_result_140 (by positivity) (line s n le).2.1,
    fun g pos => ⟨fun le => ⟨implies_field_extension_valuation_2 extend_nnreal_function conclusion_bundle_theorem pos (point s g pos le),
        implies_field_extension_valuation_3 extend_nnreal_function conclusion_bundle_theorem pos ((mordell_heights_and_laurent_derivatives.bounded_degree_bound_epsilon_equivalence _ _ _ _).1
          (differential_operator_structure.seq_elem.top integral_covering_and_lifting.coefficient_bundle.canonical_chain g s _ _ pos (point s g pos le)))⟩,
      fun n le => ⟨condition_implication_1 extend_nnreal_function conclusion_bundle_theorem pos (pair s g n pos le).2,
        condition_implication_2 extend_nnreal_function conclusion_bundle_theorem pos (resolution_approximation_system.divisor_chart_data.full_implies_reduced.1 g n s _ _ pos (pair s g n pos le).1)⟩⟩⟩

theorem height_ackermann_bounds_iff : inductive_hypothesis_bundle_field_extension_valuation := inductive_hypothesis_from_geometric_data height_bound_conjectures_2.all_bounds_with_ackermann_constants_proof explicit_height_bound_height_bound_conjectures_3 bounded_growth_with_ackermann_holds

theorem canonical_ackermann_bounds_iff_milnor_wood_equivalences : inductive_step_property_field_extension_valuation := fun s g n pos le =>
  ((small_prop_bundle_holds.counting_equiv _ _ _ 0 _).2 n).2 (((height_ackermann_bounds_iff s).2 g pos).2 n le).2

theorem divisor_ackermann_bounds_iff_milnor_wood_equivalences : combined_inductive_property := fun s n =>
  ⟨fun two le => (genus_two_equivalence_theorem n two).1 s _ _ ((height_ackermann_bounds_iff s).1 n le),
    fun g pos le => genus_g_bound_extension_theorem g n s _ _ pos (((height_ackermann_bounds_iff s).2 g pos).2 n le).1⟩

end bounded_height_framework.smooth_proper_integral_curve
