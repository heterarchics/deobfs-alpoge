import Proofs.height_place_inequality_bounds
import Proofs.height_product_formula

namespace bounded_height_framework_2.witt_vector_valuation_filtration

theorem matrix_nonvanishing_main_result : matrix_nonvanishing_property :=
  fun _ _ _ _ _ _ _ hs hX hx hV => product_formula_2.valuation_transfer_main.identity_matrix_height_bound_absolute_value_product_formula hs hx hV hX

end bounded_height_framework_2.witt_vector_valuation_filtration
