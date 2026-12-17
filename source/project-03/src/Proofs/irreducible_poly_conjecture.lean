module
public import Proofs.coprime_factorization_bounds
public import Proofs.homogenize_diophantine_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def multivar_poly_from_degree_poly (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := homogenize_polynomial_diophantine_approximation_bounds_3 d f * X 0 * X 1

def conjecture_degree_bound : Prop := ∀ D t : ℕ, good_kappa_condition_disjunction (aux_param_d_t D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def irreducible_poly_conjecture : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    height_bound_framework (d + 2) (multivar_poly_from_degree_poly d f) ∧ continuity_law_structure (multivar_poly_from_degree_poly d f) = complexification_and_tensor_lift f

def padic_norm_product_inequality : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    remaining_log_contribution S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end bounded_height_framework.diophantine_approximation_bounds_2
