module

public import Proofs.height_bound_conjecture_2
public import Proofs.algebraic_independence_bounding_2
public import Proofs.height_sum_bound
public import Proofs.weighted_homogeneous_euler
public import Proofs.finite_place_height_bounds
public import Proofs.bad_place_height_formula
public import Proofs.wronskian_dual_height_bound
public import Proofs.derivation_kernel_uniqueness

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.height_bound_implication_chain
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain bounded_height_framework.V.algebraic_independence_bounding.Field

theorem tertiary_main_theorem (f_is_additive : growth_hierarchy_axioms_algebraic_independence_bounding) (log_height_bound : log_height_bounds) (h_divisibility_cramer : divisibility_cramer_rule)
    (h_bound_53 : valuation_growth_extension) (adjoin_height_bound_main : growth_bound_valuation_helpers) (frames : size_growth_condition)
    (tower_growth_bound_iteration : implication_chain_step_2) (option_eval_helper : implication_chain_step_3) (homogenize_degree_d : implication_chain_step_4)
    (h_main_bound_5 : lifted_growth_finrank) (step_bound_transfer : system_uniform_bound) (iterated_derivation_evaluation : bounded_height_lift) (eval_sum_or_single : implication_chain_step_7)
    (chain_step : implication_chain_step_8) (coeff_norm_nullstellensatz : implication_chain_step_9) (h_height_growth : implication_chain_step_10_height_bound_implication_chain_2)
    (exists_derivations_with_range_and_nonvanishing_conditions : lift_valuation_inequality) (height_upper_bound_holds : lift_valuation_bound) (cover : implication_chain_step_13_height_bound_implication_chain_2)
    (lift_height_transfer : height_ratio_growth_bounds) (dominance_via_pointwise_bounds : property_implies_bound) : prop_level1_transfer_alt := by
  intro G G' left_kernel_of_one_minus_eps intro_hypothesis_2 strong_approximation
  obtain ⟨good, hG'⟩ := left_kernel_of_one_minus_eps
  have hL := f_is_additive G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have h_iterated_bound_3 : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ iterated_99_composition G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((h_iterated_bound_3 (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, size_bound_class.entropy_admissibility G^[99 ^ i] := fun i => intro_hypothesis_2 _ (above i)
  have fin_function_fin_equiv_combinatorics : ∀ i, direct_vanishing_property G^[99 ^ i] := fun i => strong_approximation _ (above i)
  have norm_inv_two_rat_le_one := log_height_bound _ _ (lift 1 2 (by norm_num))
  have height_of_pair_u_one := h_divisibility_cramer _ _ (lift 1 2 (by norm_num))
  have degree_bound_result := frames height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_3 _ _ (lift 2 3 (by norm_num)) norm_inv_two_rat_le_one height_of_pair_u_one (fin_function_fin_equiv_combinatorics 2)
  have hq3 := log_height_bound _ _ (lift 1 3 (by norm_num))
  have h_tower_growth_2 := tower_growth_bound_iteration _ _ (lift 3 4 (by norm_num)) hq3 degree_bound_result
  have filtration_weight := h_main_bound_5 height_bound_system.vanishing_on_nonbranch_image _ _ (lift 4 5 (by norm_num)) h_tower_growth_2
    (option_eval_helper _ _ (lift 1 4 (by norm_num))) (homogenize_degree_d _ _ (lift 1 4 (by norm_num)))
  have h_exponent_ge_six := iterated_derivation_evaluation step_bound_transfer _ _ (lift 5 6 (by norm_num)) filtration_weight
  have h_lift_bound := h_height_growth _ _ (lift 5 6 (by norm_num)) (coeff_norm_nullstellensatz _ _ (lift 4 5 (by norm_num)) (sz 4))
  have h_cubic_identity := adjoin_height_bound_main _ _ (lift 2 3 (by norm_num)) (sz 2) norm_inv_two_rat_le_one
  have h_height_bound_26 := height_upper_bound_holds _ _ (lift 3 4 (by norm_num)) (sz 3) h_cubic_identity degree_bound_result
  have h_val_lt_one_5 := lift_height_transfer height_bound_specialization.abstract_height_inequality_instance height_bound_specialization.bad_place_height_formula_main_result _ _ (top 4 (by norm_num)) (sz 4)
    (h_bound_53 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) h_height_bound_26
  exact ⟨frames height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_3 _ _ (top 2 (by norm_num)) norm_inv_two_rat_le_one height_of_pair_u_one (fin_function_fin_equiv_combinatorics 2), iterated_derivation_evaluation step_bound_transfer _ _ (top 5 (by norm_num)) filtration_weight,
    eval_sum_or_single _ _ (top 4 (by norm_num)) h_tower_growth_2, chain_step _ _ (top 5 (by norm_num)) (eval_sum_or_single _ _ (lift 4 5 (by norm_num)) h_tower_growth_2),
    exists_derivations_with_range_and_nonvanishing_conditions _ _ (top 6 (by norm_num)) h_lift_bound h_exponent_ge_six, dominance_via_pointwise_bounds derivation_logarithmic_matrix.dual_exists_theorem derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 G' h_val_lt_one_5⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.height_bound_implication_chain
