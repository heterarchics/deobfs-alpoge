module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def factorization_triples (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    fun x => x.1 * x.2.2 = m ∧ x.2.1 < x.2.2

noncomputable def sup_im_sl2z_orbit (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

def pocklington_polynomial_condition : Prop :=
  ∀ l : ℕ, l.Prime → ∃ F : Polynomial ℤ, F.natDegree = 2 * l ∧ F.leadingCoeff = -1 ∧
    F.map (Int.castRingHom (ZMod l)) = -(Polynomial.X ^ l - Polynomial.X) ^ 2 ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ factorization_triples l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modular_j_invariant_ratio τ) = ∏ x ∈ factorization_triples l, (modular_j_invariant_ratio τ - modular_j_invariant_ratio (pt x))

def non_square_factorization_condition_valuation_height_bounds_5_2 : Prop :=
  ∀ m : ℕ, 0 < m → ¬ IsSquare m → ∃ F : Polynomial ℤ, IsUnit F.leadingCoeff ∧
    ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ factorization_triples m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modular_j_invariant_ratio τ) = ∏ x ∈ factorization_triples m, (modular_j_invariant_ratio τ - modular_j_invariant_ratio (pt x))

def fixed_point_integrality_valuation_height_bounds_5_2 : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), ¬ IsSquare A.det → ∀ τ : ℍ,
    (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1) → IsIntegral ℤ (modular_j_invariant_ratio τ)

def orbit_height_sum_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ τ : ℍ, τ ∈ ModularGroup.fd → τ.im ≤ 2 → ∀ pt : ℕ × ℕ × ℕ → ℍ,
    (∀ x ∈ factorization_triples m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
    ∑ x ∈ factorization_triples m, sup_im_sl2z_orbit (pt x) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m)

end valuation_height_bounds_4
