module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 Matrix
open scoped MatrixGroups

def injective_first_column : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ stabilizer_orbit_set J, ∀ g' ∈ stabilizer_orbit_set J, g 0 0 = g' 0 0 → g 1 0 = g' 1 0 → g = g'

def linear_equation_card_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    J 1 0 ≠ 0 → ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ((stabilizer_orbit_set J).filter fun g => a * g 0 0 + b = c * g 1 0).card ≤ 4

def isotropic_vectors_exist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ ν : ZMod p → Fin 3 → ZMod p,
    (∀ t, ν t ≠ 0 ∧ ν t ⬝ᵥ ν t = 0) ∧ ∀ t t' (a : ZMod p), t ≠ t' → ν t' ≠ a • ν t

def isotropic_span_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ u₁ sum_problem_instance_parameters u₃ : Fin 3 → ZMod p, u₁ ⬝ᵥ u₁ = 0 → sum_problem_instance_parameters ⬝ᵥ sum_problem_instance_parameters = 0 →
    u₃ ⬝ᵥ u₃ = 0 → (∀ a : ZMod p, sum_problem_instance_parameters ≠ a • u₁) → (∀ a : ZMod p, u₃ ≠ a • u₁) →
      (∀ a : ZMod p, u₃ ≠ a • sum_problem_instance_parameters) → ∀ a b : ZMod p, u₃ ≠ a • u₁ + b • sum_problem_instance_parameters

def large_prime_isotropic_decomposition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 10 ^ 4 ≤ p → ∀ V : Finset (Fin 3 → ZMod p), V.card ≤ 36 →
    ∃ ν ν' : Fin 3 → ZMod p, ν ≠ 0 ∧ ν ⬝ᵥ ν = 0 ∧ ν ⬝ᵥ ν' = 0 ∧ ν' ⬝ᵥ ν' ≠ 0 ∧
      (∀ w : Fin 3 → ZMod p, w ⬝ᵥ ν = 0 → w ⬝ᵥ ν' = 0 → ∃ l : ZMod p, w = l • ν) ∧
      ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, ν ≠ a • v + b • v'

def isotropic_chain : Prop := isotropic_vectors_exist → isotropic_span_property → large_prime_isotropic_decomposition

def normalized_vector_uniqueness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 → J.det ≠ 0 →
    ∀ g ∈ stabilizer_orbit_set J, ∀ g' ∈ stabilizer_orbit_set J, ∀ v v' : Fin 3 → ZMod p, v ⬝ᵥ v ≠ 0 →
      v' ⬝ᵥ v' = v ⬝ᵥ v → g 1 0 ≠ 0 → g' 1 0 ≠ 0 → g 0 0 / g 1 0 = g' 0 0 / g' 1 0 →
        (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' → (g' = g ∧ v' = v) ∨ (g' = -g ∧ v' = -v)

def negation_and_sign_symmetry : Prop := injective_first_column → normalized_vector_uniqueness

def exponential_sum_vanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (ι : Type) (S : Finset ι)
    (f a b : ι → ZMod p) (c : ι → K) (R : ℕ), ψ ≠ 1 → (R + 1) ^ 2 ^ R < p →
    (∀ i ∈ S, ∀ j ∈ S, f i = f j → a i = a j → b i = b j → i = j) →
    (∀ z : ZMod p, (S.filter fun i => f i = z).card ≤ R) →
    (∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0) → ∀ i ∈ S, c i = 0

def character_sum_implies_exponential_sum_vanishing : Prop := additive_character_sums_zmod → exponential_sum_vanishing

def nonvanishing_double_sum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → security_parameter_bound ≤ p →
    J.trace = 0 → J.det ≠ 0 → J 1 0 ≠ 0 → s ⊆ stabilizer_orbit_set J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def dot_product_expansions_and_bounds : Prop :=
  linear_equation_card_bound → large_prime_isotropic_decomposition → normalized_vector_uniqueness → exponential_sum_vanishing → nonvanishing_double_sum

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
