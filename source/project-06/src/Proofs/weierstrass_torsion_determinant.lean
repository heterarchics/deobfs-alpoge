module
public import Proofs.galois_modular_characters
public import Proofs.weierstrass_torsion_eigenmaps

@[expose] public section

namespace valuation_height_bounds_3

theorem from_hypotheses_valuation_height_bounds_5 (h_weierstrass_surjective : weierstrass_parametrization_surjective) (h_phi_2 : p_torsion_product_number_field_valuation_height_bounds_5_3) :
    weierstrass_torsion_det_relation :=
  weierstrass_curve_torsion_action (weil_pairing_galois_action_primitive_root h_weierstrass_surjective h_phi_2)

end valuation_height_bounds_3
