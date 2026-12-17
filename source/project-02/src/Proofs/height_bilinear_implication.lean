import Proofs.height_defect_bounds

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

theorem core_conjunction (i : alias_basic_axioms_prop) (w : implication_axioms_to_approximation) (f : implication_approximation_to_step) (s : base_implies_global_bound) (sp : rank_two_boundedness_prop) (p : implication_axioms_rank_two_to_character) (e : weight_exponent_support_bounds) :
    height_inequality_statement_scheme_height_bounds :=
  e i (f (w i)) (s i (f (w i))) (p i (sp i))

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
