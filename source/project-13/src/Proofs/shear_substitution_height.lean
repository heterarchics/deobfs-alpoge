import Proofs.witt_vector_factorization
import Proofs.algebraic_height_properties

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def shear_map {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

end bounded_height_framework.height_bound_framework
