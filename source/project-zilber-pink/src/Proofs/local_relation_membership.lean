import Proofs.witt_vector_basis_decomp
import Proofs.gaussian_moment_valuation

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace local_relation_equivalence
open probabilistic_independence_bounds
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

private theorem membership_implies_local_relation {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') {U : W.M.Sub Unit} (hU : U ∈ disjoint_complement_family W I) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y → ∀ a, finite_strict_complete_distance.theta_log_map (U ⊓ y.step a) = finite_strict_complete_distance.theta_log_map U * finite_strict_complete_distance.theta_log_map (y.step a) := fun hy a => by
    have := meet_pow_valuation_multiplicative hU (hy.identity_lift_in_equivalence_class hd.symm a)
    rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, inf_comm, mul_comm] at this
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, pairing_multiplicative_formula (indep hx), pairing_multiplicative_formula (indep hx'), h.step_mean]
  ring

private theorem condition_implies_pairing {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') {S : W.M.Sub Unit} (hS : is_disjoint_from W I S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x.translate_step (-x.step_mean)) (x'.translate_step (-(-x.step_mean))) U := fun {U} => by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left]
    constructor <;> intro e <;> linarith
  have mass : lift_sum_formula (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (finite_strict_complete_distance.relation_closed_under_generated_sub (h.translate_step _) ?_ (fun U hU => shift.1 (membership_implies_local_relation h hx hx' hU)) hS)
  rw [step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, mass]
  ring

end local_relation_equivalence

theorem is_witt_vector_advanced_properties : local_relation_equivalence := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up bounded_of_succ
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.implies_module_map_teichmuller_5]
  obtain ⟨d, on⟩ := S.exists_d_for_span_membership ok hN
  exact fun t => local_relation_equivalence.condition_implies_pairing n.weight_inverse_exists up bounded_of_succ (on.identity_lift_in_equivalence_class singleton_disjoint_from_punctured t)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
