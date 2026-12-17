import Proofs.good_valuation_transfer
import Proofs.subring_gamma_transfer
set_option autoImplicit false
namespace ideal_saturation_main_theorems.B

theorem B_implies_spec : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → Spec := fun o E Ω R R' _ _ _ _ _ _ _ _ _ j fg li => by
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  let j' : R →ₐ[E] R' := ⟨j, li.1⟩
  have g : derivation_approximation_framework.algebraic_elements_in_bottom E R := fun a h => IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one E a
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible h.isIntegral)))
  exact valuation_matrix_bounds.from_avg j' ((o.to_function.1 E Ω R' R j' fg g li.2).2.1 _ _ (Module.Basis.ofVectorSpace E R).linearIndependent) li.2.1 fg

end ideal_saturation_main_theorems.B
