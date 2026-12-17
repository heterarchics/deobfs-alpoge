module
public import Proofs.non_integral_j_invariant
public import Proofs.eisenstein_weierstrass_point
public import Proofs.galois_surjectivity_bound

@[expose] public section

namespace valuation_height_bounds_3

theorem non_cm_and_nonzero_discriminant_valuation_height_bounds_5_3 : non_cm_and_nonzero_discriminant_valuation_height_bounds_5_2 :=
  ⟨fun _ _ _ W _ hj ↦ non_integral_j_invariant_implies_curve_property W hj, weierstrass_curve_not_smooth⟩

end valuation_height_bounds_3
