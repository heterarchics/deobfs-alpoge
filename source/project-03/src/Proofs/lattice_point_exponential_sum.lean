module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.brunn_minkowski_lattice
open Real Finset

def lattice_points_on_line (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ (ω₁ ω₂ c : ℂ) (R : ℝ), LinearIndependent ℝ ![ω₁, ω₂] ∧ ∀ ξ ∈ S, ‖ξ.1 * ω₁ + ξ.2 * ω₂ - c‖ = R

def sum_product_over_equal_sum_tuples (l : ℕ) (S : Finset (ℤ × ℤ)) (b : ℤ × ℤ → ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset fun _ : Fin l => S, ∑ y ∈ Fintype.piFinset fun _ : Fin l => S with ∑ i, x i = ∑ i, y i,
    (∏ i, b (x i)) * ∏ i, b (y i)

def exponential_sum_on_lattice (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (x y : ℝ) : ℂ :=
  ∑ ξ ∈ S, a ξ * Complex.exp (2 * π * Complex.I * (ξ.1 * x + ξ.2 * y))

def power_sum_x (p : ℝ) (f : ℝ → ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ‖f x y‖ ^ p

def bilinear_sum_bound (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (S : Finset (ℤ × ℤ)), lattice_points_on_line S → ∀ b : ℤ × ℤ → ℝ,
  (∀ ξ, 0 ≤ b ξ) → sum_product_over_equal_sum_tuples l S b ≤ K l * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def Lp_to_L2_interpolation_bound (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ S : Finset (ℤ × ℤ), lattice_points_on_line S →
  ∀ a : ℤ × ℤ → ℂ, power_sum_x p (exponential_sum_on_lattice S a) ≤ K l * (∑ ξ ∈ S, ‖a ξ‖ ^ 2) ^ (p / 2)

open Laplacian in
def elliptic_function_Lp_bound (K : ℕ → ℕ) : Prop := ∀ (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 2 * l → ∀ ω₁ ω₂ : ℂ,
  LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
    (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
      power_sum_x p (fun x y => F (x * ω₁ + y * ω₂)) ≤ K l * power_sum_x 2 (fun x y => F (x * ω₁ + y * ω₂)) ^ (p / 2)

end valuation_height_bounds_3.brunn_minkowski_lattice
