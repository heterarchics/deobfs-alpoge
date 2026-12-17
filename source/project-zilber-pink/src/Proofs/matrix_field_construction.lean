import Proofs.lifting_approximation_conditions
import Proofs.witt_vector_unitary
import Proofs.unitary_approximation_over

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def matrix_field_construction (ξ : encoding_function_type W n) (E : G.seminorm_structure dep → saturation_set → ZMod (p ^ n)) (y : ι → witt_vector_over_Zp p)
    (T : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)) : W.M.F :=
  ξ E (Matrix.of (G.apply_group_element_at_index dep y fun α => Pi.single α 1)) (G.wt dep (Z_F_family T) 0)

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_frobenius_approximation_main
