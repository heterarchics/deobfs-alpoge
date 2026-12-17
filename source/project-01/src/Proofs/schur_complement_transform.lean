module
public import Proofs.localized_matrix_ring

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def matrix_to_symmetric_form (τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangle_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then τ p.1.1 p.1.1 / 2 else τ p.1.1 p.1.2

theorem symmetric_form_involutive {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    matrix_from_symmetric_function (matrix_to_symmetric_form τ) = τ := by
  ext i j
  rw [matrix_entry_formula_gaussian_theta_transformations_3]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [matrix_to_symmetric_form, h.le, not_le.2 h, h.ne]
  · simp only [matrix_to_symmetric_form, le_refl, dite_true, ite_true]
    ring
  · simp [matrix_to_symmetric_form, h.le, not_le.2 h, h.ne, hτ.apply i j]

def extend_action_with_factor (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (x : extended_domain_as_option g → ℂ) : extended_domain_as_option g → ℂ :=
  fun o => o.elim (x none * factor (matrix_from_extended_function x)) fun p => matrix_to_symmetric_form (act (matrix_from_extended_function x)) p

theorem extend_action_preserves_matrix {act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hact : ∀ τ, τ.IsSymm → (act τ).IsSymm) (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : extended_domain_as_option g → ℂ) :
    matrix_from_extended_function (extend_action_with_factor act factor x) = act (matrix_from_extended_function x) := by
  exact symmetric_form_involutive (hact _ (symmetric_matrix_construction_is_symmetric _))

theorem extend_action_none_case (act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
    (factor : Matrix (Fin g) (Fin g) ℂ → ℂ) (x : extended_domain_as_option g → ℂ) :
    extend_action_with_factor act factor x none = x none * factor (matrix_from_extended_function x) := rfl

def matrix_invert_step (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def schur_complement_vector (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) : Fin (g + 1) → ℂ :=
  fun i => if i = 0 then z 0 / τ 0 0 else z i - z 0 * τ 0 i / τ 0 0

def schur_prefactor (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : ℂ := (-I * τ 0 0) ^ (-(1 / 2 : ℂ))

end bounded_height_framework_2.gaussian_theta_transformations
