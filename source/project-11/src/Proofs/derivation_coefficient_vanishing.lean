import Proofs.alg_indep_bounding_framework

section

noncomputable section

namespace multivariate_polynomial_homogeneous.height_bound_framework_3.derivation_height_bounds.size_parameter_class
open MvPolynomial

def derivation_evaluation_formula : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end multivariate_polynomial_homogeneous.height_bound_framework_3.derivation_height_bounds.size_parameter_class
