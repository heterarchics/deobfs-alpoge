module
public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework

variable {ι : Type} [DecidableEq ι]

def option_split_by_finset (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def mv_polynomial_split_vars (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (option_split_by_finset T) W)

def jacobian_matrix_of_polynomials (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework

def jacobian_determinant_nonvanishing_jacobian_criterion_and_polynomial_splitting : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → aeval x (jacobian_matrix_of_polynomials T ρ).det ≠ 0

def jacobian_determinant_as_derivation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (jacobian_matrix_of_polynomials T ρ).det else 0

def derivation_evaluation_formula : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def split_polynomial_degree_bound : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → main_estimates_and_descent g W → ∃ β : {i // i ∉ T} →₀ ℕ, (mv_polynomial_split_vars T W).coeff β ≠ 0 ∧ main_estimates_and_descent g ((mv_polynomial_split_vars T W).coeff β) ∧
    ∀ β' ∈ (mv_polynomial_split_vars T W).support, β.degree ≤ β'.degree

def split_vars_ring_homomorphism : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mv_polynomial_split_vars T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def jacobian_criterion_main : Prop := jacobian_determinant_nonvanishing_jacobian_criterion_and_polynomial_splitting → jacobian_determinant_as_derivation → derivation_evaluation_formula → split_polynomial_degree_bound →
  split_vars_ring_homomorphism → evaluation_complexity_bound_bounded_complexity_framework_3

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
