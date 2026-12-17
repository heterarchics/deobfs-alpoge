import Proofs.evaluation_bound_parameters

namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant

def prime_bound_implies_positive : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end bounded_height_framework.E.local_field_graph_evaluation
