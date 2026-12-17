module
public import Proofs.sl2z_lift_count_modular_norm
public import Proofs.gauss_sum_counting_lower_bound

@[expose] public section

namespace valuation_height_bounds_4

theorem two_function_equivalence_mod_p (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (T : ℕ) :
    count_lifts_to_sl2_mod_p p g T = gauss_sum_counting_bounds.fiber_card p g T :=
  rfl

theorem lift_count_lower_bound : lift_count_lower_bound_statement := by
  intro p _ g T hT hT₀
  rw [two_function_equivalence_mod_p]
  exact gauss_sum_counting_bounds.lower_bound_on_counting_function_SL2 g hT hT₀

end valuation_height_bounds_4
