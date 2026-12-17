module
public import Proofs.rigid_pair_iteration

@[expose] public section

namespace valuation_height_bounds_4

open MvPolynomial rigid_pair

theorem iterated_map_eval_property_main : iterate_eval_commutes := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [iterated_polynomial_substitution_resultant_iteration]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.iterated_polynomial_substitution_resultant_iteration i) (f.form e)).symm

end valuation_height_bounds_4
