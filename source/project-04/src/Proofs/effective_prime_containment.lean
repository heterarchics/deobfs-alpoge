import Proofs.effective_vanishing_prop
import Proofs.interpolation_degree_bounds
set_option autoImplicit false

theorem transcendence_main_conjectures.valuation_approximation_interpolation.W.effective_vanishing_implies_prime_containment : transcendence_main_conjectures.W.W_prop_definition := fun vanishing_ideal =>
  ⟨fun σ => effective_complexity_bounds.U 9 (transcendence_main_conjectures.valuation_approximation_interpolation.W.S_bound σ), transcendence_main_conjectures.valuation_approximation_interpolation.W.c_bound, fun _ _ _ _ _ u _ l _ c => transcendence_main_conjectures.valuation_approximation_interpolation.W.variety_decomposition_main vanishing_ideal u l c⟩
