module
public import Proofs.height_bound_conditions
public import Proofs.p_adjointness_conjecture
public import Proofs.lattice_weil_pairing

@[expose] public section

namespace valuation_height_bounds_4

theorem height_lower_bound_chain_to_final (h_ghost_ball_bounds : reduction_step_mod_p) (h_inj_result : prime_zmod_existence_of_solution)
    (root_height_eq : implication_to_two_conclusions) (h_3 : implication_to_height_bound_valuation_height_bounds_5) (component_weight_3 : height_lower_bound_from_upper_valuation_height_bounds_5_3)
    (hTop : chain_to_final_result_valuation_height_bounds_5_3) : cm_prime_isogeny_condition :=
  have hL : kohnen_existence := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := h_ghost_ball_bounds p t hp ht
    exact h_inj_result p t N₀ m₀ c F hp ht h
  hTop component_weight_3 (h_3 hL) (root_height_eq hL).1

def cm_isogeny_class_condition_implication_chain : Prop :=
  cm_prime_isogeny_condition → isogeny_pair_prime_bound → two_curve_height_bound_valuation_height_bounds_5_3 → height_bound_main_proposition_valuation_height_bounds_5_3 →
    isogeny_from_large_prime_and_conditions → analytic_to_algebraic_isogeny_conjecture_valuation_height_bounds_5_2 → cm_isogeny_class_condition

end valuation_height_bounds_4
