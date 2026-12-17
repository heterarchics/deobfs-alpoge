import Proofs.valuation_discriminant_bound_2
import Proofs.noetherian_filtration_step
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
theorem fin : exists_torsion_bound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S h => h.den.elim fun e ⟨Δ, m, z, b⟩ => computable_with_exp_bound.existence_of_valuation_step S h e Δ m z b
end transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent
