import Proofs.heights_main_conjunction
import Proofs.uniform_height_bound_9

namespace bounded_height_framework.height_bound_conjectures_2

theorem diophantine_approximation_bound_height_bound_conjectures_3 (s g n : ℕ) (pos : 0 < g) (le : g + n ≤ s) :
    main_quantitative_condition g n s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 23 s + 4 * s) :=
  resolution_approximation_system.divisor_chart_data.full_implies_reduced.1 g n s _ _ pos (bounded_growth_computable_holds.2 s g n pos le).1

end bounded_height_framework.height_bound_conjectures_2
