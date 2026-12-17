import Proofs.transcendence_schanuel_condition
import Proofs.valuation_approximation_2

namespace bounded_height_framework.algebraic_independence_derivations

theorem ackermann_nine_is_growth_bound : algebraic_elements_in_adjoin fun n => ack 9 (n + 1) := fun n => transcendence_main_conjectures.Top.top_level_lemma_12 n _ le_rfl

theorem schanuel_condition_holds_transcendence_schanuel : height_bound_ackermann_19_transcendence_schanuel := (malle_conjecture_full_conclusion ackermann_nine_is_growth_bound).1.1

theorem shift_variable_hom : schneider_transcendence_height := (malle_conjecture_full_conclusion ackermann_nine_is_growth_bound).1.2.1

theorem effective_nullstellensatz_conjecture_holds_transcendence_schanuel : main_multivariable_approximation := (malle_conjecture_full_conclusion ackermann_nine_is_growth_bound).1.2.2.1

theorem scaled_weighted_bound : sign_type_decomposition_exists_sign_decomposition_obstruction := (malle_conjecture_full_conclusion ackermann_nine_is_growth_bound).1.2.2.2

end bounded_height_framework.algebraic_independence_derivations
