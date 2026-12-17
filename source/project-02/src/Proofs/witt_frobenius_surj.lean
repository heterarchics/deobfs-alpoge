import Proofs.approximation_main_framework

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
open bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_vector_frobenius_2

theorem witt_vector_frobenius_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : witt_vector_over_Zp p → witt_vector_over_Zp p) := by
  have h := (WittVector.frobeniusEquiv p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end witt_vector_frobenius_2

theorem frobenius_compatibility_existence : witt_vector_frobenius_2 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, ∃ x : witt_vector_over_Zp p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (witt_vector_frobenius_2.witt_vector_frobenius_surjective p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
