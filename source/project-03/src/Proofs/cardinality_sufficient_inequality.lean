module
public import Proofs.witt_valuation_ball

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem conditional_cardinality_to_sufficient_inequality (hC : cardinality_bound_inequality) : sufficient_condition_inequality := fun n d e ν hn he hν hc =>
  uniform_cardinality_condition n d e ν fun p _ => hC p n d e ν hn he hν hc

end bounded_height_framework.diophantine_approximation_bounds_2
