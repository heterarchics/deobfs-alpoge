import Proofs.homogeneous_ideal_properties
import Proofs.prime_ideal_properties
import Proofs.valuation_ideal_factorization

set_option autoImplicit false

theorem ideal_saturation_main_theorems.W.theorem_w_in_namespace : ideal_saturation_main_theorems.auxiliary_data_spectral_sl2_analytic → derivation_frame_existence.primcodable_structure.closure_under_arithmetic → ideal_saturation_main_theorems.local_ring_unit_property → ideal_saturation_main_theorems.W.Order → ideal_saturation_main_theorems.W.growth_function_lower_bounds := fun o _ _ ord N n d a b K _ _ O I v m s _ G _ h sum_is_type_fn e => by
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p, f, p', r⟩ := ord N n d a b K O I v m s π ir
  exact ideal_theory_valuation.index_type_constructor o.sat o.gen o.cramer o.ideal_char_result o.closure O m (ideal_theory_prime_homogeneous.bounded_product_transfer o.sat m) rfl ir p f p' r G h sum_is_type_fn e
