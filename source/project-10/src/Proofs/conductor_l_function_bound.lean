module
public import Proofs.conjecture_height_bound_expr
public import Proofs.height_bound_conjecture_b

public section

namespace valuation_height_bounds_4

theorem height_bound_from_conductor_divisibility (hdvd : conductor_divisibility_valuation_height_bounds_5_2) (h_conductor_bounds : conductor_bounds) :
    height_bound_conjecture_valuation_height_bounds_5_4 :=
  conjecture_a_holds hdvd h_conductor_bounds

theorem l_function_bound_from_conductor_divisibility (hdvd : conductor_divisibility_valuation_height_bounds_5_2) (h_extra_42 : conductor_divides_1728_disc_valuation_height_bounds_5_2) :
    l_function_value_bound_valuation_height_bounds_5 :=
  conjecture_b_holds hdvd h_extra_42

end valuation_height_bounds_4
