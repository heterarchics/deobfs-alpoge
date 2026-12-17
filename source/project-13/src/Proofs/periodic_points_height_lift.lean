import Proofs.abc_height_conjecture

section

noncomputable section
namespace bounded_height_framework.periodic_points_height_bound
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)

end bounded_height_framework.periodic_points_height_bound
