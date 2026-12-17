module
public import Proofs.theta_series_shift_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

def theta_function_kernel (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def multiset_product_of_reals (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def shifted_lattice_sum (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, multiset_product_of_reals s (fun j => n j + a j) * theta_function_kernel τ z fun j => n j + a j

def scaled_lattice_sum (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, multiset_product_of_reals s (fun j => u j + M * k j) * theta_function_kernel τ z fun j => u j + M * k j

def rational_point_lattice_term (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : derivation_rank_kernel_structure g M) : ℂ :=
  shifted_lattice_sum s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def trace_imaginary (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def positive_definite_imaginary_bound (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  symmetric_positive_definite_complex_matrix τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def quadrant_condition {M : ℕ} (c : derivation_rank_kernel_structure g M) (s : derivation_rank_kernel_structure g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def section_satisfies_quadrant_condition {M : ℕ} (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) : Prop :=
  ∀ s, quadrant_condition (σ s) s

def product_theta_series_over_sigma (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) : ℂ :=
  ∏ s, theta_series_zero_linear_term M τ (σ s)

end bounded_height_framework_2.gaussian_theta_transformations
