import Proofs.local_field_solution_bound

namespace bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant

def bounded_rule_values : Prop := ∀ (T : bounded_height_framework_2.problem_data) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.problem_valid → 0 < J → bounded_height_framework_2.E.admissible_data_approximation_framework_2 T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J ∧ bounded_height_framework_2.iterate_F_R (y r.z f.ϖ) / J ≤ 1

def prime_bound_implies_positive : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def computability_of_composite : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (bounded_height_framework_2.E.composite_bound_p D P)

end bounded_height_framework_2.E.local_field_graph_evaluation
