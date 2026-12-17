import Proofs.smooth_curve_polynomials
import Proofs.witt_congruence_pair

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (sig)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

namespace witt_vector_pair_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def pair_def : tree_lift_data p (Fin 2) (computable_with_exp_bound K (ring_dim r m)) :=
  ![teichm_ller_lift p (ring_dim r m) K index_type_convenience.index_zero_index_type_convenience ^ r * aeval (teichm_ller_lift p (ring_dim r m) K) (polynomial_a r),
    teichm_ller_lift p (ring_dim r m) K index_type_convenience.index_one_index_type_convenience ^ r * aeval (teichm_ller_lift p (ring_dim r m) K) (polynomial_b r)]

end witt_vector_pair_constructions
open witt_vector_pair_constructions

end bounded_height_framework.A
