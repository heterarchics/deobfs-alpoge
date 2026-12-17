module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open diophantine_approximation_height_bounds Real Module Matrix
open scoped Classical

def combined_conjecture_hypothesis : Prop := prime_polynomial_bound_statement (10 ^ 700) 120 ∧ prime_polynomial_bound_in_height (10 ^ 700) 120

variable {p : ℕ}

noncomputable def combined_index_map (Λ : PeriodPair) (a : Fin 2 → ZMod p) : ℂ :=
  ((a 0).val * Λ.ω₁ + (a 1).val * Λ.ω₂) / p

noncomputable def weierstrass_sum [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (z : Fin 2 → ℂ) : ℂ :=
  ∑ m, c m * ∏ i, Λ.weierstrassP (z i + combined_index_map Λ (m i))

noncomputable def directional_derivative_of_weierstrass_sum [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (v : Fin 2 → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (fun t : ℂ => weierstrass_sum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + t • v)) 0

def good_basis_structure_valuation_transcendence_main (Λ : PeriodPair) : Prop := ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2

def no_complex_multiplication (Λ : PeriodPair) : Prop :=
  ∀ α : ℂ, (∀ ω ∈ Λ.lattice, α * ω ∈ Λ.lattice) → ∃ n : ℤ, α = n

def subgroup_derivative_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (T : ℕ), 3 ≤ p → no_complex_multiplication Λ → c ≠ 0 →
    (∀ a ∈ A, ∀ m, c (m + a) = c m) → 1 ≤ T → (∀ v, ∀ k < 10 * T, directional_derivative_of_weierstrass_sum Λ c v k = 0) →
      Nat.card A * T ^ 2 ≤ (300 * p ^ 2) ^ 2 ∨ ∃ ν : Fin 2 → ℤ, IsCoprime (ν 0) (ν 1) ∧
        max (ν 0).natAbs (ν 1).natAbs ^ 2 *
          {v | ∃ a ∈ A, v = (fun i => (ν i : ZMod p)) ᵥ* a}.ncard * T ≤ 300 * p ^ 2

def linear_dependence_from_vanishing_derivatives : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (N T : ℕ) (l : ℝ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 3 ≤ p → 10 ^ 8 ≤ l → good_basis_structure_valuation_transcendence_main Λ →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ‖Λ.ω₁‖⁻¹ ≤ exp (l / 100) → (p : ℝ) ≤ exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 →
    N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N → (∀ i m, c i (m + 1) = c i m) → (∀ i m, ‖c i m‖ ≤ exp l) →
    (∀ b : Fin N → ℤ, (∀ i, |b i| ≤ 2 ^ T) → ∀ a ≤ T, ∀ k < T,
      directional_derivative_of_weierstrass_sum Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k = 0 ∨
        exp (-(l ^ 2 * T / 10)) ≤ ‖directional_derivative_of_weierstrass_sum Λ (∑ i, (b i : ℂ) • c i) ![1, (a : ℕ)] k‖) →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ ∀ v, ∀ k < T, directional_derivative_of_weierstrass_sum Λ (∑ i, (b i : ℂ) • c i) v k = 0

abbrev hypothesis_bundle_discriminant_height_main : Type := algebraicClosure ℚ ℂ

noncomputable def sum_of_two_lattice_shifts (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : ℂ :=
  combined_index_map Λ h + combined_index_map Λ a

def j_invariant_galois_condition (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 ∧ ((j : hypothesis_bundle_discriminant_height_main) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3 ∧
  (∃ u v : L, ((u : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₂ ∧ ((v : hypothesis_bundle_discriminant_height_main) : ℂ) = Λ.g₃) ∧
  ∃ x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → hypothesis_bundle_discriminant_height_main,
    (∀ h a, (x h a : ℂ) = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a)) ∧
    ∀ σ ∈ L.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ h a,
      σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g)

def eigenspace_of_vector (ν : Fin 2 → ZMod p) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) := {a | ∃ t : ZMod p, ν ᵥ* a = t • ν}

def span_of_identity_and_J (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  {a | ∃ s t : ZMod p, a = s • 1 + t • J}

def is_special_matrix_set (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  (∃ ν, ν ≠ 0 ∧ A = eigenspace_of_vector ν) ∨ ∃ J, trace_zero_nonsingular_det J ∧ A = span_of_identity_and_J J

noncomputable def loc_scale (d : ℕ) (h : ℝ) (p : ℕ) : ℝ := 10 ^ 8 + 10 ^ 4 * d * (h + log p + 1)

def main_conjecture_statement_main_result_and_hypothesis_chain : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), good_basis_structure_valuation_transcendence_main Λ → no_complex_multiplication Λ →
    is_special_matrix_set A → j_invariant_galois_condition L j Λ A → (p : ℝ) ≤ loc_scale (finrank ℚ L) (ht j) p ^ 30

end valuation_height_bounds_4.main_result_and_hypothesis_chain
