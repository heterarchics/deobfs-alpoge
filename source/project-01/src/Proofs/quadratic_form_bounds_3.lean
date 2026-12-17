import Mathlib

namespace quadratic_form_bounds

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def pullback_section_to_ring (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def equiv_structure (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, pullback_section_to_ring P x ≤ c * pullback_section_to_ring Q x

structure pos_def_separated_adjoint_bounded (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ pullback_section_to_ring P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, pullback_section_to_ring P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * pullback_section_to_ring P x

def section_data (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, pullback_section_to_ring P ((↑) ∘ x i) ≤ ρ

def t_bound_exponent (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def rho_t_bound (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end quadratic_form_bounds
