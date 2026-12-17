module
public import Proofs.cubic_sqrt_height_bound
public import Proofs.resultant_height_bounds_3
public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open Real Polynomial diophantine_approximation_height_bounds NumberField

def resultant_height_bound_explicit (M : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, 2 ≤ H → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (H : ℝ) ^ M f.natDegree n * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ)

end valuation_height_bounds_4
