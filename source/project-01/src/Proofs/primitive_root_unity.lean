import Proofs.empty_module_29
import Proofs.theta_function_lattice_3
import Proofs.symplectic_complex_fundamentals

namespace vanishing_ideal_cone_geometry

open Matrix MvPolynomial ring_automorphism_lifting.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def condition_P (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end vanishing_ideal_cone_geometry
