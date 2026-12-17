module
public import Proofs.j_invariant_height_bound
public import Proofs.number_field_height_bounds_3

@[expose] public section

namespace valuation_height_bounds_3

theorem height_bound_conjecture_instance : height_bound_conjecture_valuation_height_bounds_5_3 :=
  fun _ _ _ _ _ _ hj0 hj1 reduction_coordinate_height_dichotomy hn hM => number_field_height_valuation_bounds.height_upper_bound_number_field_height_valuation_bounds hj0 hj1 reduction_coordinate_height_dichotomy hn hM

theorem height_bound_from_small_prime_sums_instance : height_bound_from_small_prime_sums :=
  fun _ _ _ _ _ habc hκ _ _ _ _ hj0 hj1 reduction_coordinate_height_dichotomy hn hM hE hθ =>
    number_field_height_valuation_bounds.height_inequality_j habc hκ hj0 hj1 reduction_coordinate_height_dichotomy hn hM hE hθ

end valuation_height_bounds_3
