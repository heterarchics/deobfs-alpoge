import Proofs.lifting_approximation_conditions
import Proofs.witt_vector_unit_construction
import Proofs.unitary_over_stabilizer

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework_2.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def matrix_field_construction (ξ : encoding_function_type W n) (E : G.dimension_parameters dep → product_finite_type → ZMod (p ^ n)) (y : ι → witt_vector_over_Zp p)
    (T : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) : W.M.F :=
  ξ E (Matrix.of (G.adjugate_matrix_from_b dep y fun α => Pi.single α 1)) (G.wt dep (chi_extended T) 0)

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
