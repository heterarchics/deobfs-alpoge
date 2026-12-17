import Proofs.tower_iterate_ackermann_bound
import Proofs.iterated_growth_bounds_3
import Proofs.height_proportionality_relation

namespace abelian_variety_computability

open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.recursive_bound_theorems matrix_quadratic_forms_2

def ackermann9_bound_prop : Prop := local_solutions_and_height_equality ∧ (torsion_or_size_bound fun g d => _root_.ack 9 (g + d + 5)) ∧
  (dense_orbit_prime_bound fun g d => _root_.ack 9 (g + d + 5)) ∧ dense_orbit_intertwined_cover fun g d => _root_.ack 9 (g + d + 5)

theorem ackermann9_bound_holds (h : height_approximation_main.main_conjunction_statement) : ackermann9_bound_prop := by
  obtain ⟨feasible_set_def, named, sizes, mono⟩ := h
  have good := tower_double_exp_ackermann_bound.monomial_product_derivation_bound
  have low := tower_double_exp_ackermann_bound.tower_iterate_ack_bound 4
  generalize tower_double_exp_ackermann_bound.shifted_n = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => iterated_99_composition K (n + t)) (fun t n => iterated_99_composition K (n + t)) (tower_growth_iteration_bounds.gauss_norm good)
  have le (g d : ℕ) := ((sizes _ _).2 (iterated_99_composition K) good.iterated_99_composition (fun t n => (congrArg (iterated_99_composition K) (add_comm n t)).le)
    (fun t n => (congrArg (iterated_99_composition K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨feasible_set_def, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end abelian_variety_computability
