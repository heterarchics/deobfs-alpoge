import Proofs.nonvanishing_height_scheme
import Proofs.theta_series_quadratic_forms

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.shifted_kernel_sum_bounds
open MvPolynomial Complex
open scoped Nat

variable {g : ℕ}

def shifted_kernel_summand (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  F (fun j => v j + M * k.1 j) (fun j => v' j + M * k.2 j) * theta_function_kernel τ 0 (fun j => v j + M * k.1 j) *
    theta_function_kernel τ 0 (fun j => v' j + M * k.2 j)

def shifted_kernel_sum (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (v v' : Fin g → ℝ) : ℂ :=
  ∑' k, shifted_kernel_summand M τ F v v' k

def complex_eval_multivariate_poly (P : MvPolynomial (Fin g) ℂ) (u u' : Fin g → ℝ) : ℂ :=
  eval (fun j => (u j : ℂ) + I * u' j) P

def vanishing_shifted_sum_prop : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ), 0 < M →
  symmetric_positive_definite_complex_matrix τ → (∀ c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M, shifted_eval_sum τ c P = 0) → ∀ a a' : Fin g → Fin M,
    shifted_kernel_sum M τ (complex_eval_multivariate_poly P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) = 0

def bound_d_n_M (d n : ℕ) : ℕ := (n + 1) ^ ((n + 1) * d)

def multivariate_eval_bound_on_grid_shifted_kernel_sum_bounds_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (Q : MvPolynomial ι ℂ) (ε : ℝ),
  Q.totalDegree ≤ n → (∀ j : ι → Fin (n + 1), ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ ≤ ε) →
    ∀ x : ι → ℝ, ‖eval (fun i => (x i : ℂ)) Q‖ ≤ ε * bound_d_n_M (Fintype.card ι) n * (1 + ∑ i, |x i|) ^ (Fintype.card ι * n)

def complexity_bound_gd (g d : ℕ) : ℕ := 2 ^ (4 * (g + d + 4)) * (g + 1)!

def summable_series_exp_decay_bound : Prop := ∀ (g d M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ) (B : ℝ)
  (v v' : Fin g → ℝ), matrix_quadratic_forms_2.hermite_reduction_conditions τ → complexity_bound_gd g d ≤ M → (∀ j, |v j| ≤ 1) → (∀ j, |v' j| ≤ 1) →
    (∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) →
      Summable (shifted_kernel_summand M τ F v v') ∧
        ‖∑' k, if k = 0 then 0 else shifted_kernel_summand M τ F v v' k‖ ≤ B * Real.exp (-M) * ‖theta_function_kernel τ 0 v * theta_function_kernel τ 0 v'‖

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.shifted_kernel_sum_bounds
