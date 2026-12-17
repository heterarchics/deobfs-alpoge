import Proofs.valuation_covering_conditions
import Proofs.derivation_valuation_bound_3
set_option autoImplicit false

namespace transcendence_main_conjectures.derivation_valuation_weierstrass.W

theorem weierstrass_main_theorem (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework) : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (derivation_preserves_valuation_ring_derivation_valuation_weierstrass lifted_char_poly_eval valuation_extension_property_instance shift_deriv fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β index_three box_power a => (derivation_preserves_valuation_ring_derivation_valuation_weierstrass lifted_char_poly_eval valuation_extension_property_instance shift_deriv fg d δ fun j n => a _ (m j n)).2 β index_three box_power⟩

end transcendence_main_conjectures.derivation_valuation_weierstrass.W
