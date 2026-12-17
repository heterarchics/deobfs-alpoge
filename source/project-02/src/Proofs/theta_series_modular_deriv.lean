import Mathlib

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations

open NumberField Height Module Matrix Complex

variable {g : ℕ}

def height_bound_siegel_lemma (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := τ.IsSymm ∧ (τ.map Complex.im).PosDef

abbrev derivation_rank_kernel_structure (g M : ℕ) := (Fin g → Fin M) × (Fin g → Fin M)

def theta_series_shifted_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) :
    ℂ :=
  ∑' n : Fin g → ℤ, let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
    exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ fun j =>
      z j + ((c.2 j : ℕ) : ℂ) / M))

def theta_series_zero_linear_term (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M) : ℂ :=
  theta_series_shifted_gaussian_theta_transformations M τ 0 c

abbrev upper_triangle_indices (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}

def symmetric_single_entry_matrix (p : upper_triangle_indices g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

def theta_derivative_in_modular_direction (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : derivation_rank_kernel_structure g M)
    (p : upper_triangle_indices g) : ℂ :=
  deriv (fun t : ℂ => theta_series_zero_linear_term M (τ + t • symmetric_single_entry_matrix p) c) 0 / (2 * Real.pi * I)

abbrev Frame (g M : ℕ) := Option (upper_triangle_indices g) → derivation_rank_kernel_structure g M

def determinant_via_basis (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  (Matrix.of fun s t : Option (upper_triangle_indices g) =>
    t.elim (theta_series_zero_linear_term M τ (f s)) fun p => theta_derivative_in_modular_direction M τ (f s) p).det

def f_b_plus_one_sq (g : ℕ) : ℕ := g * (g + 1) / 2 + 1 + 2 * (g + 1)

def proportional_to_embedding {ι L : Type} [Field L] (i : L →+* ℂ) (f : ι → ℂ) (y : ι → L) : Prop :=
  ∃ κ : ℂ, f = κ • (i ∘ y)

end bounded_height_framework.gaussian_theta_transformations

end
