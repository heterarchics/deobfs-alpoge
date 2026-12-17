import Proofs.ackermann_dominance
import Proofs.no_counterexample_gcd
import Proofs.bad_places_finiteness
import Proofs.uniform_height_bound_9
import Proofs.diophantine_approx_bound_5
import Proofs.transcendental_hyperelliptic_derivative
import Proofs.poly_height_bounds
import Proofs.degree_root_separation
import Proofs.algebraic_independence_lindelof
import Proofs.finite_place_height_bound

namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2

def measure_minkowski_constructions : Prop := ∀ s : ℕ,
  (∀ n ≤ s, root_separation_bound_statement n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → main_bound_statement g s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 22 s) ∧
      height_bound_property_field_extension_valuation g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    pair_bound_statement g n s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 23 s) ∧ extension_character_bound_statement g n s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 23 s + 4 * s)

def key_estimate_hypothesis : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → uniform_height_bound_field_extension_valuation_2 g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → uniform_height_bound_field_extension_valuation_2 g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 23 s + 4 * s)

def no_estimate_for_large_c_field_extension_valuation_3 : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ uniform_height_bound_field_extension_valuation_2 (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ uniform_height_bound_field_extension_valuation_2 g 0 r c' c B

theorem equals_24 : iterated_ack_function = iterated_ackermann_composite_height_bound_conjectures_3 24 := by
  rw [iterated_ack_function, iterated_ackermann_composite_height_bound_conjectures_3]

theorem implies_main_conclusions (T : constructible_set_conclusion_bundle) (U : conclusion_bundle_structure) : measure_minkowski_constructions := fun s =>
  ⟨fun n le => epsilon_enlargement T U adelic_structure.main_result_140 (by positivity)
      (equals_24 ▸ (iterated_ackermann_dominance.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨implies_field_extension_valuation_2 T U pos (computability_and_growth_bound_iter22.2 s g pos le),
        implies_field_extension_valuation_3 T U pos ((mordell_heights_and_laurent_derivatives.bounded_degree_bound_epsilon_equivalence _ _ _ _).1 (combinatorial_bound_g_le_s s g pos le))⟩,
      fun n le => ⟨condition_implication_1 T U pos (bounded_growth_computable_holds.2 s g n pos le).2,
        condition_implication_2 T U pos (diophantine_approximation_bound_height_bound_conjectures_3 s g n pos le)⟩⟩⟩

theorem conclusions_from_T_U (T : constructible_set_conclusion_bundle) (U : conclusion_bundle_structure) : no_root_separation_bound_field_extension_valuation_2 ∧ adelic_transcendence_setup :=
  ⟨main_result_assembly_field_extension_valuation T U adelic_structure.main_result_140 height_bound_conjectures_2.invariant_2.1 height_bound_conjectures_2.invariant_2.2.1,
    height_bound_triple_conclusion T Field.herbrand_dimension_formula_2.admissible_extension_algHom mordell_heights_and_laurent_derivatives.no_counterexample_conjunction⟩

theorem main_theorem_weight_bounded_below (T : constructible_set_conclusion_bundle) (U : conclusion_bundle_structure) (V : small_prop_bundle) : key_estimate_hypothesis ∧ no_estimate_for_large_c_field_extension_valuation_3 :=
  ⟨fun s g pos => ⟨fun le => (V.counting_equiv _ _ _ _ _).1.2 (((implies_main_conclusions T U s).2 g pos).1 le).2,
      fun n le => ((V.counting_equiv _ _ _ 0 _).2 n).2 (((implies_main_conclusions T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (conclusions_from_T_U T U).2.1 n pos c hc c' B ((V.counting_equiv _ _ _ _ _).1.1 h),
      fun g r hg hr h => (conclusions_from_T_U T U).2.2 g r hg hr c hc c' B ((V.counting_equiv _ _ _ _ _).1.1 h)⟩⟩

theorem conjunction_of_two_properties_for_types_T_U (T : constructible_set_conclusion_bundle) (U : conclusion_bundle_structure) : graded_index_type ∧ pair_existence_and_spectrum :=
  ⟨good_and_implies T Field.herbrand_dimension_formula_2.admissible_extension_algHom uniform_boundedness_holds height_bound_conjectures_2.auxiliary_transfer_and_pair_spectrum,
    backward_case_result T U Field.herbrand_dimension_formula_2.admissible_extension_algHom finiteness_of_bad_places_conjecture_holds height_bound_conjectures_2.auxiliary_transfer_and_pair_spectrum⟩

end bounded_height_framework.smooth_proper_integral_curve
