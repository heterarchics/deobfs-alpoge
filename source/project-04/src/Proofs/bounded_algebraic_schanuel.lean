import Proofs.homogeneous_system_transcendence
set_option autoImplicit false

namespace formal_provable_type_class_framework
open E291425

def size_bound_class (σ : ℕ) (a : dual_algebraic_closure_Q) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure bounded_degree_polynomial_system (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : homogeneous_triple_with_trivial_zero N d
  x : Fin (N + 1) → dual_algebraic_closure_Q
  W : Set (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, size_bound_class σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, size_bound_class σ (x j)
  triple_from_pair : all_homogeneous_derivation_conductor_valuation W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, size_bound_class σ (A.coeff m)

def spectral_gap_estimate (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : bounded_degree_polynomial_system σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.vanishing_iterate_set D.x D.W ↔ n + (G σ).factorial ∈ D.f.vanishing_iterate_set D.x D.W)

def reduction_axioms : Prop := ∃ G : ℕ → ℕ, Computable G ∧ spectral_gap_estimate G

end formal_provable_type_class_framework
