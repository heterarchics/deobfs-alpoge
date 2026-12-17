module
public import Proofs.diophantine_tower_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def linear_substitution_diophantine_approximation_bounds_3 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end bounded_height_framework.diophantine_approximation_bounds_2
