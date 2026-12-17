import Proofs.herbrand_dim_curve_reduction
import Proofs.height_valuation_bounds
import Proofs.hyperelliptic_transcendental

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

theorem main_hypothesis_bundle_assembled : core_hypotheses_bundle :=
  have s := Field.seq_elem
  have p := s.main_hypotheses_bundle s.closure
  ⟨s.closure, p, s.has_neg_order_element s.closure p, s.cardinality_delta_norm_bounds integral_covering_and_lifting.coefficient_bundle.canonical_chain s.closure p (s.has_neg_order_element s.closure p),
    Field.conjunction_2, Field.herbrand_dimension_formula_2.degree_plus_one_le_val_plus_bound⟩

theorem fiber_count_table : Field.herbrand_dimension_formula_2.power_condition ∧ Field.herbrand_dimension_formula_2.dimension_formula_conjecture :=
  ⟨Field.herbrand_dimension_formula_2.seq_elem.slope Field.seq_elem.closure, Field.herbrand_dimension_formula_2.seq_elem.dimension_formula_conjecture_2 integral_covering_and_lifting.coefficient_bundle.canonical_chain⟩

theorem diophantine_approximation_existence_mordell_heights_and_laurent_derivatives (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, bounded_degree_bound_property_mordell_heights_and_laurent_derivatives g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (bounded_degree_bound_epsilon_equivalence _ _ _ _).1 (combinatorial_bound_g_le_s s g pos le)⟩

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
