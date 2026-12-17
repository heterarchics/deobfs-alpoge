module
public import Proofs.group_law_structure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure covering_data_structure_derivation_height_main (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  r₁ : ℕ
  D : ℕ
  Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  base_change_index : Fin (r₁ + 1) → Fin (r + 1)
  quotient_by_class : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  n₀ : ℕ
  eqn : Fin n₀ → ι
  pos : 0 < D
  homogeneous_degree : ∀ d, (quotient_by_class d).IsHomogeneous (D - 1)
  eq_mul : ∀ d, Φ d = X (base_change_index d) * quotient_by_class d
  y_bound_implies_integral : ∀ ν : Fin (r + 1) →₀ ℕ, ν.degree = D → ∃ p : MvPolynomial (Fin (r₁ + 1)) k, p.IsHomogeneous 1 ∧
    aeval Φ p - monomial ν 1 ∈ Ideal.span (Set.range ρ)
  mem_span : ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i))
  cover : ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), x b = 1 →
    (∀ j, aeval x (ρ j) = 0) → ∃ d, base_change_index d = b ∧ aeval x (Φ d) ≠ 0

end valuation_height_bounds_4.derivation_height_main
