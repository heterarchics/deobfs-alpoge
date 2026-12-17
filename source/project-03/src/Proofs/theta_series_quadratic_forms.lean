import Proofs.theta_determinant_equiv

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def gl_transform (U : GL ν ℤ) (Y : Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  ((U : Matrix ν ν ℤ).map (↑))ᵀ * Y * (U : Matrix ν ν ℤ).map (↑)

noncomputable def imaginary_quadratic_form_matrix_quadratic_forms (Ω : Matrix ν ν ℂ) (x : ν → ℝ) : ℝ := x ⬝ᵥ Ω.map im *ᵥ x

noncomputable def trace_imaginary (Ω : Matrix ν ν ℂ) : ℝ := ∑ i, (Ω i i).im

def good_bound_structure_ackermann_iterate_bounds_3 (K : ℕ) (Ω : Matrix ν ν ℂ) : Prop := ∀ x : ν → ℝ, ∑ i, x i ^ 2 ≤ K * imaginary_quadratic_form_matrix_quadratic_forms Ω x

def exp_growth_bound_matrix_quadratic_forms (p : (ν → ℝ) → ℂ) : Prop := ∀ x, ‖p x‖ ≤ Real.exp (∑ i, |x i|)

noncomputable def gaussian_kernel (Ω : Matrix ν ν ℂ) (s x : ν → ℝ) : ℂ := ex (embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x + 2 * (embed_real_to_complex_complex_exponential_fundamentals x ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals s))

noncomputable def theta_series_sum_matrix_quadratic_forms (N : ℕ) (Ω : Matrix ν ν ℂ) (s v : ν → ℝ) (p : (ν → ℝ) → ℂ) : ℂ :=
  ∑' n : ν → ℤ, p (fun i => v i + N * n i) * gaussian_kernel Ω s fun i => v i + N * n i

noncomputable def power_sum_x (Ω : Matrix ν ν ℂ) (a : V ν) (p : (ν → ℝ) → ℂ) : ℂ :=
  ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2)) * theta_series_sum_matrix_quadratic_forms 1 Ω a.2 a.1 p

end

variable {g : ℕ}

noncomputable def schur_complement_matrix_quadratic_forms_2 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  of fun i j => Y i.succ j.succ - Y 0 i.succ * Y 0 j.succ / Y 0 0

structure reduced_form_condition (Y : Matrix (Fin g) (Fin g) ℝ) : Prop where
  size : ∀ i j, |Y i j| ≤ g * Y j j
  form : ∀ x : Fin g → ℝ, ∑ i, Y i i * x i ^ 2 ≤ (g + 1).factorial * (x ⬝ᵥ Y *ᵥ x)

structure witt_polynomial_data (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop where
  symm : Ω.IsSymm
  re_bound : ∀ i j, |(Ω i j).re| ≤ 1 / 2
  half_sum_bounded_by_top : ∀ i, 1 / 2 ≤ (Ω i i).im
  hermite : reduced_form_condition (Ω.map im)

def def_factorial_power_bound (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end matrix_quadratic_forms
