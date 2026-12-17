import Proofs.fredholm_trace_pair

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open Module
open scoped Classical

set_option linter.unusedVariables false

def trace_axioms : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V],
  (∀ E E' : A →ₗ[k] V, finite_range_endomorphism E → finite_range_endomorphism E' → finite_range_endomorphism (E + E') ∧ finite_range_endomorphism (E - E')) ∧
  (∀ (W : Type) [AddCommGroup W] [Module k W] (E : A →ₗ[k] V) (E' : V →ₗ[k] W),
    finite_range_endomorphism E ∨ finite_range_endomorphism E' → finite_range_endomorphism (E' ∘ₗ E)) ∧
  (∀ (E E' : End k A) (a : k), finite_range_endomorphism E → finite_range_endomorphism E' →
    trace_of_endomorphism (E + E') = trace_of_endomorphism E + trace_of_endomorphism E' ∧ trace_of_endomorphism (E - E') = trace_of_endomorphism E - trace_of_endomorphism E' ∧ trace_of_endomorphism (a • E) = a * trace_of_endomorphism E) ∧
  (∀ (u : A →ₗ[k] V) (v : V →ₗ[k] A), finite_range_endomorphism u → trace_of_endomorphism (u ∘ₗ v) = trace_of_endomorphism (v ∘ₗ u)) ∧
  (∀ (r : ℕ) (q : Fin r → A) (m : Matrix (Fin r) (Fin r) k) (E : End k A), LinearIndependent k q →
    (∀ f, E f ∈ Submodule.span k (Set.range q)) → (∀ i, E (q i) = ∑ j, m i j • q j) → finite_range_endomorphism E ∧ trace_of_endomorphism E = m.trace) ∧
  ∀ (I : Type) (s : Finset I) (E : End k (I →₀ k)), (∀ v, (E v).support ⊆ s) →
    finite_range_endomorphism E ∧ trace_of_endomorphism E = ∑ x ∈ s, E (Finsupp.single x 1) x

def trace_intertwiner_properties : Prop := ∀ (k A V : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
  (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T T' : End k A) (U U' : End k V), fredholm_pair_condition p s →
    finite_range_endomorphism (p ∘ₗ T - U ∘ₗ p) → finite_range_endomorphism (p ∘ₗ T' - U' ∘ₗ p) →
    modified_trace_pair p s (T * T' - T' * T) (U * U' - U' * U) = 0 ∧ finite_range_endomorphism (p ∘ₗ (T * T' - T' * T) - (U * U' - U' * U) ∘ₗ p) ∧
    modified_trace_pair p s (T + T') (U + U') = modified_trace_pair p s T U + modified_trace_pair p s T' U' ∧
    ∀ u_sub, finite_range_endomorphism (U - u_sub) → modified_trace_pair p s T u_sub = modified_trace_pair p s T U + trace_of_endomorphism (U - u_sub)

def graded_structure_axioms : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B),
  (∀ β f, ∃ i, Y.G β i f) ∧ (∀ T T', Y.component_eval_map (T + T') = Y.component_eval_map T + Y.component_eval_map T') ∧
  ∀ (T : End k A) D N, Y.bounded_shift_condition T D N →
    (∀ D' N', D ⊆ D' → N ≤ N' → Y.bounded_shift_condition T D' N') ∧
    (∀ T', Y.bounded_shift_condition T' D N → Y.bounded_shift_condition (T * T' - T' * T) D (2 * N)) ∧
    (∀ β j lo hi f, Y.G β lo f → j + N < hi → Y.c β j (T f) = ∑ l ∈ Finset.Ico lo hi, Y.m T β j l * Y.c β l f) ∧
    ∀ f β (i : ℕ), (∀ f', Y.G β 0 f' → Y.c β (neg_index_shift i) (T f') = 0) → Y.q_cross_term (T f) (β, i) = Y.component_eval_map T (Y.q_cross_term f) (β, i)

def graded_commutator_formula : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B) s
  (T T' : End k A) D N, fredholm_pair_condition Y.q_cross_term s → Y.bounded_shift_condition T D N → Y.bounded_shift_condition T' D N →
    Y.power_ring_hom s (T + T') = Y.power_ring_hom s T + Y.power_ring_hom s T' ∧
    Y.power_ring_hom s (T * T' - T' * T) = ∑ β ∈ D, ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
      (Y.m T' β (neg_index_shift j) l * Y.m T β l (neg_index_shift j) - Y.m T β (neg_index_shift j) l * Y.m T' β l (neg_index_shift j))

def witt_vector_over_Zp : Prop := ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B) s (n : ℤ)
  (T T' : End k A) α α', fredholm_pair_condition Y.q_cross_term s → Y.branch_data n T α → Y.branch_data n T' α' →
    6 * Y.power_ring_hom s (T * T' - T' * T) = (quadratic_integer_function n : k) * determinant_wronskian_lattice_reduction_core α α'

def bounded_approximation_arrays : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B) (n : ℤ) state_type_bounded_approximation_arrays Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A), Y.approximation_data_dual_basis_matrix_structure n state_type_bounded_approximation_arrays Γ π D e q → ∃ s : (B × ℕ →₀ k) →ₗ[k] A,
    (∀ f, f - s (Y.q_cross_term f) ∈ Submodule.span k (Set.range q)) ∧
    (∀ v, ∀ y ∈ (v - Y.q_cross_term (s v)).support, y.1 ∈ state_type_bounded_approximation_arrays ∧ (y.2 : ℤ) < n) ∧
    (∀ x ∈ D, ∀ j, s (Finsupp.single (π x, j) 1) = e x j) ∧
    ∀ β ∈ state_type_bounded_approximation_arrays, ∀ j : ℕ, (j : ℤ) + 1 < n → s (Finsupp.single (β, j) 1) = 0

def graded_trace_bound : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B) (n : ℤ) state_type_bounded_approximation_arrays Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T : End k A) (α : B → ℤ → k) (N : ℕ) (τ : k),
  Y.approximation_data_dual_basis_matrix_structure n state_type_bounded_approximation_arrays Γ π D e q → Y.branch_data n T α →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ state_type_bounded_approximation_arrays then 1 else 0) → α β i = 0) →
  trace_decomposition_lattice_reduction_core (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    ∃ s, fredholm_pair_condition Y.q_cross_term s ∧ 2 * Y.power_ring_hom s T = 2 * τ - ((n * (n - 1) : ℤ) : k) * ∑ β ∈ state_type_bounded_approximation_arrays, α β 1

def graded_trace_decomposition : Prop := ∀ (k A B ι : Type) [Field k] [AddCommGroup A] [Module k A] (Y : zeta_function_structure k A B) (n : ℤ) state_type_bounded_approximation_arrays Γ
  (π : ι → B) D e (r : ℕ) (q : Fin r → A) (T T₀ T₁ T₂ : End k A) (α α₀ α₁ α₂ : B → ℤ → k) (N : ℕ) (τ : k),
  Y.approximation_data_dual_basis_matrix_structure n state_type_bounded_approximation_arrays Γ π D e q → Y.branch_data n T α → Y.branch_data n T₀ α₀ → Y.branch_data n T₁ α₁ → Y.branch_data n T₂ α₂ →
  T + T = (T₀ * T₂ - T₂ * T₀) + (T * T₁ - T₁ * T) →
  (∀ β i, i < (if β ∈ D.image π then 1 - (N : ℤ) else if β ∈ state_type_bounded_approximation_arrays then 1 else 0) → α β i = 0) →
  trace_decomposition_lattice_reduction_core (fun x i => Y.c (π x) i) T n (fun x => α (π x) 1) D N e q τ →
    12 * τ = (quadratic_integer_function n : k) * (determinant_wronskian_lattice_reduction_core α₀ α₂ + determinant_wronskian_lattice_reduction_core α α₁) + ((6 * n * (n - 1) : ℤ) : k) * ∑ β ∈ state_type_bounded_approximation_arrays, α β 1

def derivation_matrix_trace_formula : Prop := ∀ (k : Type) [Field k] (d : Derivation ℤ k k) (r : ℕ) (g : Matrix (Fin r) (Fin r) k),
  g.det ≠ 0 → (g.map d * g⁻¹).trace = d g.det / g.det

def trace_axioms_renamed : Prop := trace_axioms
def trace_axioms_imply_intertwiner : Prop := trace_axioms → trace_intertwiner_properties
def graded_structure_renamed : Prop := graded_structure_axioms
def trace_to_commutator_formula_implication : Prop := trace_axioms → trace_intertwiner_properties → graded_structure_axioms → graded_commutator_formula
def graded_commutator_scalar_identity_implication : Prop := graded_structure_axioms → graded_commutator_formula → witt_vector_over_Zp
def squarefree_splitting_implication : Prop := bounded_approximation_arrays
def graded_trace_bound_from_lattice_axioms : Prop := trace_axioms → graded_structure_axioms → bounded_approximation_arrays → graded_trace_bound
def derivation_and_valuation_properties : Prop := graded_structure_axioms → graded_commutator_formula → witt_vector_over_Zp → graded_trace_bound → graded_trace_decomposition
def derivation_matrix_trace_formula_proposition : Prop := derivation_matrix_trace_formula

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
