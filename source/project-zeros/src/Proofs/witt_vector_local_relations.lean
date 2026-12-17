module

public import Proofs.witt_vector_shift
public import Proofs.gaussian_moment_valuation
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.complete_metric_smul_module
public import Proofs.matroid_filtration_valuation
public import Proofs.indicator_matrix_lattice
public import Proofs.bounded_orbit_measure_convexity
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.joint_measure_shifts
public import Proofs.submodule_invariant_endomorphism
public import Proofs.zmod_gauss_sum_decomposition_2
public import Proofs.sub_unit_predicate_lattice

@[expose] public section

open scoped NNReal
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace local_relation_equivalence
open probabilistic_independence_bounds
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

private theorem membership_implies_local_relation {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') {U : W.M.Sub Unit} (hU : U ∈ disjoint_complement_family W I) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y → ∀ a, finite_strict_complete_distance.is_pow_of_succ (U ⊓ y.step a) = finite_strict_complete_distance.is_pow_of_succ U * finite_strict_complete_distance.is_pow_of_succ (y.step a) := fun hy a => by
    have := meet_pow_valuation_multiplicative hU (hy.sqrt_2 hd.symm a)
    rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, inf_comm, mul_comm] at this
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, pairing_multiplicative_formula (indep hx), pairing_multiplicative_formula (indep hx'), h.step_mean]
  ring

private theorem condition_implies_pairing {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : W.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') {S : W.M.Sub Unit} (hS : is_disjoint_from W I S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level x x' U ↔ step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (x.translate_step (-x.step_mean)) (x'.translate_step (-(-x.step_mean))) U := fun {U} => by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left]
    constructor <;> intro e <;> linarith
  have mass : top_val (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (finite_strict_complete_distance.relation_closed_under_generated_sub (h.translate_step _) ?_ (fun U hU => shift.1 (membership_implies_local_relation h hx hx' hU)) hS)
  rw [step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, mass]
  ring

end local_relation_equivalence

theorem is_witt_vector_advanced_properties : local_relation_equivalence := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up eval_composed_with_w_nonzero
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.implies_module_map_teichmuller_5]
  obtain ⟨d, on⟩ := S.exists_d_for_span_membership ok hN
  exact fun t => local_relation_equivalence.condition_implies_pairing n.top_relation up eval_composed_with_w_nonzero (on.sqrt_2 singleton_disjoint_from_punctured t)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
