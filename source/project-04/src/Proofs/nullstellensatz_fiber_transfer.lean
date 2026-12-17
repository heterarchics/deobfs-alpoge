module
public import Proofs.bounded_poly_dependence

@[expose] public section

noncomputable section
namespace bounded_polynomial_systems.option_elimination_reduction
open MvPolynomial bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)

def auxiliary_natural_bound (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def aux_bound_exp (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def noether_lemma_statement : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def schwartz_lemma_statement : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def hilbert_nullstellensatz_statement : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ auxiliary_natural_bound (card ι) g) ∧ ∑ i, h i * f i = 1

def fiber_nonempty_noether_lemma_and_nullstellensatz {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def uniform_fiber_transfer : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, main_estimates_and_descent g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), main_estimates_and_descent (aux_bound_exp M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, main_estimates_and_descent (aux_bound_exp M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (fiber_nonempty_noether_lemma_and_nullstellensatz Y c' ↔ fiber_nonempty_noether_lemma_and_nullstellensatz Y c)

def implication_chain_prop_nullstellensatz_and_uniform_fiber : Prop := noether_lemma_statement → schwartz_lemma_statement → hilbert_nullstellensatz_statement

def reverse_implication_prop : Prop := hilbert_nullstellensatz_statement → uniform_fiber_transfer

end bounded_polynomial_systems.option_elimination_reduction
