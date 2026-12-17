module
public import Mathlib

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def linear_recurrence_step_height_and_lattice_definitions_2 (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def iterate_recurrence (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (linear_recurrence_step_height_and_lattice_definitions_2 N c)^[k] u0 ⟨0, h⟩ else 0

def bounded_hitting_time (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, iterate_recurrence N c u0 k = 0) → ∃ k ≤ B N M, iterate_recurrence N c u0 k = 0

def computable_bound_exists_height_and_lattice_definitions_2 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ bounded_hitting_time B

def list_recurrence_height_and_lattice_definitions (c u0 : List ℤ) (k : ℕ) : ℤ :=
  iterate_recurrence c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def list_recurrence_zero_decidable_height_and_lattice_definitions_2 : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, list_recurrence_height_and_lattice_definitions p.1 p.2 k = 0

def recurrence_zero_set_characterization_height_and_lattice_definitions_2 : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    list_recurrence_height_and_lattice_definitions p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ int_to_real_embedding_periodic_function_fourier ∈ (Z p).2, int_to_real_embedding_periodic_function_fourier.1 ≤ k ∧ k % int_to_real_embedding_periodic_function_fourier.2 = int_to_real_embedding_periodic_function_fourier.1 % int_to_real_embedding_periodic_function_fourier.2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
