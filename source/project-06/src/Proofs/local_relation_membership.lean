import Proofs.witt_vector_basis_decomp
import Proofs.gaussian_step_meet_valuation

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace local_relation_equivalence
open probabilistic_independence_bounds
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

private theorem membership_implies_local_relation {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x') {U : W.M.Sub Unit} (hU : U ∈ complement_family W I) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y → ∀ a, finite_strict_complete_distance.log_cubed_bound (U ⊓ y.step a) = finite_strict_complete_distance.log_cubed_bound U * finite_strict_complete_distance.log_cubed_bound (y.step a) := fun hy a => by
    have := meet_measure_multiplicative_for_span hU (hy.sqrt_2 hd.symm a)
    rwa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, inf_comm, mul_comm] at this
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, pairing_factorization_for_independent_sub (indep hx), pairing_factorization_for_independent_sub (indep hx'), h.step_mean]
  ring

private theorem pred_implies_mem_range {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x') {S : W.M.Sub Unit} (hS : in_complement_family W I S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x.is_unit_translation (-x.step_mean)) (x'.is_unit_translation (-(-x.step_mean))) U := fun {U} => by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left]
    constructor <;> intro e <;> linarith
  have mass : top_val (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (finite_strict_complete_distance.equivalence_preserved_in_closure (h.is_unit_translation _) ?_ (fun U hU => shift.1 (membership_implies_local_relation h hx hx' hU)) hS)
  rw [step_function_structure_entropy_decomposition_determinant.mass_add_const, mass]
  ring

end local_relation_equivalence

theorem is_witt_vector_advanced_properties : local_relation_equivalence := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up eval_composed_with_w_nonzero
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.implies_module_map_teichmuller_3]
  obtain ⟨d, on⟩ := S.exists_divisor_with_height_bound ok hN
  exact fun t => local_relation_equivalence.pred_implies_mem_range n.H_dominates_image up eval_composed_with_w_nonzero (on.sqrt_2 singleton_disjoint_from_erased t)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
