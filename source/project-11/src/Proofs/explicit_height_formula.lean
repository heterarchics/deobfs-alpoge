import Proofs.alg_closure_complex_embedding
import Proofs.number_field_degree_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.explicit_height_formula

def explicit_height_bound_formula_explicit_height_formula (g : ℕ) : ℕ := g ^ g * (g + 1) + 2 * g + number_field_height_witt.cubic_degree_bound_number_field_height_witt g

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.explicit_height_formula

end

end
