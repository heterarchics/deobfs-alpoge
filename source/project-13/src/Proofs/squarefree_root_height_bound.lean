import Proofs.diophantine_approx_height_bounds

section

noncomputable section
namespace bounded_height_framework.height_bound_squarefree_roots
open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

section
variable {F : Type} [Field F] [NumberField F]

def sum_nat_abs_coeffs_height_bounds_transfer (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def normalized_log_discriminant_height_bound_squarefree_roots : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def main_multivariable_approximation (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def bounded_height_for_squarefree_roots (m d : ℕ) (C : ℝ) : Prop := ∀ N, main_multivariable_approximation N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * normalized_log_discriminant_height_bound_squarefree_roots F + 200 * m ^ 2 * (sum_nat_abs_coeffs_height_bounds_transfer f + 1) + C

def independent_pair_structure : Prop := ∀ m d, ∃ C, bounded_height_for_squarefree_roots m d C

end bounded_height_framework.height_bound_squarefree_roots
