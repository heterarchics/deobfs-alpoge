import Proofs.admissible_prime_approximation
import Proofs.lattice_interpolation_height

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.adic_divisibility_auxiliary
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def evaluate_sum_on_type (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    tower_double_exp_bound.eval_sum_type_case (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def degree_map_on_type (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    tower_double_exp_bound.number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → tower_double_exp_bound.entropy_method_data ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end multivariate_polynomial_homogeneous.adic_divisibility_auxiliary
