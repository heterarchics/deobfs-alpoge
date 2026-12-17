import Proofs.good_valuation_family
import Proofs.valuation_discriminant_bound_2
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation
theorem valuation_discriminant_bound_in_char_zero (k : Type) [Field k] [CharZero k] : valuation_bound_on_basis k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (dual_basis_structure_galois_valuation_descent.J.wronskian_valuation_strict_bound (dual_basis_structure_galois_valuation_descent.function_pullback_morphism k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end transcendence_bounded_freeness.char_zero_reduction_valuation
