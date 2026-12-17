import Proofs.schanuel_valuation_conclusion
import Proofs.vojta_transcendence_step

namespace bounded_height_framework.transcendence_schanuel

theorem rule_pair_list : height_data_structure_ultrafilter_limit_independence fun n => 2 ^ 2 ^ (n + 12) := fun n k K _ _ _ _ z D a b c d μ T e f =>
  (valuation_axioms_and_properties.uniform_bound_to_conclusion_property : transcendence_main_conjectures.valuation_axioms_and_properties.height_data_structure_ultrafilter_limit_independence) n k K z D a b c d μ T e f _ le_rfl

theorem schanuel_condition_holds_transcendence_schanuel : height_bound_ackermann_19_transcendence_schanuel := (malle_conjecture_full_conclusion rule_pair_list).1

theorem shift_variable_hom : schneider_transcendence_height := (malle_conjecture_full_conclusion rule_pair_list).2.1

theorem effective_nullstellensatz_conjecture_holds_transcendence_schanuel : main_multivariable_approximation := (malle_conjecture_full_conclusion rule_pair_list).2.2

end bounded_height_framework.transcendence_schanuel
