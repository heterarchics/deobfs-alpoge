import Proofs.aeval_valuation_bound
import Proofs.aeval_degree_bound

namespace bounded_height_framework_2.main_multivariable_approximation

theorem irreducible_polynomial_characterization_holds : irreducible_polynomial_characterization := by
  intro k K _ _ _ n j ξ w hξ
  constructor
  · exact degree_bound_aeval.exists_monic_irreducible_vanishing_polynomial ξ w hξ
  · rintro ⟨Q, hQ, -, hw, hb⟩
    exact degree_bound_aeval.monic_poly_resultant_condition ξ w Q hQ hw hb

end bounded_height_framework_2.main_multivariable_approximation
