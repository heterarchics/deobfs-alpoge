module

public import Proofs.entropy_step_convolution
public import Proofs.convex_cone_partial_sums
public import Proofs.padic_matrix_height_bounds_2
import Proofs.step_function_measure_bounds
import Proofs.sieve_mass_height_bound
import Proofs.submodule_relation_lattice

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

def foldr_update (u : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, -(u : ℚ); 0, 1]

end additive_combinatorics_sieve
