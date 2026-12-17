module
public import Proofs.weierstrass_eisenstein_invariants
public import Proofs.finite_field_covering

@[expose] public section

namespace valuation_height_bounds_4

open Matrix

theorem matrix_factorization_finite_set_holds : matrix_factorization_finite_set := by
  intro p _ μ M M' hp hμ h
  exact matrix_action_equality_from_finite_set μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, h_all_in_k0⟩ => ⟨hU, by rw [h_all_in_k0, Matrix.mulVec_mulVec]⟩

end valuation_height_bounds_4
