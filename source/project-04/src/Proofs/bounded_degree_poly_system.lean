import Proofs.weighted_vanishing_setup
set_option autoImplicit false

namespace bounded_ackermann_dependence_framework
open E291425

def size_bound_class (σ : ℕ) (a : dual_algebraic_closure_Q) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure bounded_degree_polynomial_system (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, homogeneous_triple_with_trivial_zero 1 (d i)
  x : ι → Fin 2 → dual_algebraic_closure_Q
  W : Set (MvPolynomial (ι × Fin 2) dual_algebraic_closure_Q)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, size_bound_class σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, size_bound_class σ (x i j)
  triple_from_pair : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, size_bound_class σ (A.coeff m)

def bounded_degree_polynomial_system.vanishing_iterate_set {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : bounded_degree_polynomial_system σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).small_truncation_span (D.x p.1) (n p.1) p.2) A = 0}

def matrix_split_data : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : bounded_degree_polynomial_system σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.vanishing_iterate_set ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.vanishing_iterate_set)

def good_family_preservation : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : bounded_degree_polynomial_system σ ι), ∀ n ∈ D.vanishing_iterate_set,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ algebraic_height_dependence.span_set n₀ V ∧ algebraic_height_dependence.span_set n₀ V ⊆ D.vanishing_iterate_set

end bounded_ackermann_dependence_framework
