import Mathlib

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def finite_range_endomorphism (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def trace_of_endomorphism (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def fredholm_pair_condition (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := finite_range_endomorphism (.id - s ∘ₗ p) ∧ finite_range_endomorphism (.id - p ∘ₗ s)

def modified_trace_pair (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  trace_of_endomorphism ((.id - s ∘ₗ p) ∘ₗ T) + trace_of_endomorphism (p ∘ₗ T ∘ₗ s - U)

def neg_index_shift (j : ℕ) : ℤ := -((j : ℤ) + 1)

def quadratic_integer_function (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure zeta_function_structure where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (neg_index_shift x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace zeta_function_structure
variable (Y : zeta_function_structure k A B)

def q_cross_term : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem dual_basis_finsupp_eval (f : A) (x : B × ℕ) : Y.q_cross_term f x = Y.c x.1 (neg_index_shift x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def component_eval_map (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.q_cross_term (T (Y.t x.1 (neg_index_shift x.2)))).filter fun y => y.1 = x.1

def power_ring_hom (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := modified_trace_pair Y.q_cross_term s T (Y.component_eval_map T)

def bounded_shift_condition (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure branch_data (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  convolution_identity_D : ∃ D N, Y.bounded_shift_condition T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (neg_index_shift x.2)).Finite

structure approximation_data_dual_basis_matrix_structure (n : ℤ) (state_type_bounded_approximation_arrays : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ state_type_bounded_approximation_arrays
  low : ∀ f, (∀ β ∈ state_type_bounded_approximation_arrays, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ state_type_bounded_approximation_arrays, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ state_type_bounded_approximation_arrays, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ state_type_bounded_approximation_arrays, ∀ i, Y.c β (neg_index_shift i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.q_cross_term f y = v y

end zeta_function_structure

def determinant_wronskian_lattice_reduction_core (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def trace_decomposition_lattice_reduction_core (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (neg_index_shift j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (neg_index_shift j) (T (e x j)) - a x * ((neg_index_shift j + n : ℤ) : k))

def is_basis_of (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
