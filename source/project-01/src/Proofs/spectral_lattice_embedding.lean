import Proofs.lattice_theta_classification
import Proofs.symplectic_integer_pairing

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {g c : ℕ}

structure spectral_projection_structure (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, affine_transform Ω (e a) = N *ᵥ affine_transform Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure integral_lattice_embedding (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  symm_implies : symmetric_positive_definite_imaginary Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, affine_transform Ω (T a) = A *ᵥ affine_transform Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = lattice_span l → ∃ l', a = lattice_span l'

def range_of_embedding (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' lattice_span approximation_hypotheses_valuation_definitions.isogeny_addition_formula).range

def negation_closed_subgroup (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | integer_symplectic_pairing Λ b}
  add_mem' := integer_symplectic_pairing.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [approximation_hypotheses_valuation_definitions.sym_neg_left, e, Int.cast_neg]⟩

def main_approximation_statement_matrix_quadratic_forms : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), symmetric_positive_definite_imaginary Ω → Even N → N ≠ 0 → (∀ F ∈ S, periodic_eigenform_structure N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, spectral_projection_structure Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (tower_exponent_bound_matrix_quadratic_forms g N ^ 2).factorial • (x - e x) = (N : ℝ) • lattice_span l

end matrix_quadratic_forms_2
