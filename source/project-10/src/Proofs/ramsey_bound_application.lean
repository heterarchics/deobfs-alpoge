import Proofs.combinatorial_size_bounds
import Proofs.diophantine_complexity
import Proofs.diophantine_complexity_bounds
import Proofs.power_two_complexity
import Proofs.growth_condition_target
import Proofs.local_solvability_conjecture
import Proofs.good_poly_uniform_bound
import Proofs.main_hypothesis_established
import Proofs.diophantine_log_inequality

namespace bounded_height_framework.adelic_transcendence_setup

theorem structure_relation : multi_type_ramsey_bound witt_vector_submodule_bounds base_5ary_function :=
  opaque_main_theorem_diophantine_complexity_bounds _ (trivial_implication_wrapper weighted_degree_support.property_holds_weighted_degree_support_2 _ (implies_bounded_complexity_main (eventually_rat_approximation_pow4.to_fin_n diophantine_approximation_bounds.schanuel_constants.main_hypothesis_established)))

theorem main_conjunction_under_growth_and_size (max_distance : ∀ j, 2 ≤ j → log_product_lower_bound_diophantine_complexity_bounds j (eval_with_offset base_5ary_function j)) (size : size_exponential_bound) (nat : diophantine_approximation_implication)
    (h : main_implication_log_bound) : diophantine_approximation_height_bounds.diophantine_approximation_claim ∧ diophantine_approximation_height_bounds.log_inequality_triple_bound :=
  ⟨approximation_from_hypotheses_power_of_two_bounds max_distance (size_bound_implies_iterated_bound_proof size) nat, fun a b c ha hb hab e hc hl => by
    simpa using log_bound_from_main_at_12_78 max_distance (size_bound_implies_iterated_bound_proof size) h a b c ha hb hab e hc (by simpa using hl)⟩

end bounded_height_framework.adelic_transcendence_setup
