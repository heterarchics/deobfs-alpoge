module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
open MvPolynomial

namespace aeval_determinant_commute

theorem aeval_matrix_det_commutes {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end aeval_determinant_commute

theorem jacobian_nondegeneracy_transfer_theorem : jacobian_nondegeneracy_transfer := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx det_bound_divisibility h0
  apply det_bound_divisibility
  rw [← aeval_determinant_commute.aeval_matrix_det_commutes] at h0 ⊢
  exact hx _ h0

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function
