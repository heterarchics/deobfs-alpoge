module
public import Proofs.subspace_filtration_bound
import Proofs.submodule_lattice_preserve

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem one_point_map_respects_coelement (a : ZMod p) : proportional_entries_from (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem embed_zero_teichmuller_lift_aggregation : proportional_entries_from (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [one_point_map_respects_coelement, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem embed_one_teichmuller_lift_aggregation : proportional_entries_from (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [one_point_map_respects_coelement, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_infinity : proportional_entries_from (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev onepoint_image_finset_probabilistic_independence_bounds (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem lattice_map_compat : onepoint_image_finset_probabilistic_independence_bounds K = (onepoint_image_finset_probabilistic_independence_bounds (ZMod p)).map (proportional_entries_from p) := by
  classical
  ext v
  simp [onepoint_image_finset_probabilistic_independence_bounds, embed_zero_teichmuller_lift_aggregation, embed_one_teichmuller_lift_aggregation, ring_hom_preserves_infinity]

theorem onepoint_image_card_eq_k (K : Type) [Field K] : (onepoint_image_finset_probabilistic_independence_bounds K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem scaling_preserves_property_one_point_lattice_measure_convolution {L : OnePoint K → filtration_structure_filtration_weight_decomposition M} (hL : separated_section_structure p L) (i : ℕ) :
    separated_section_structure p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.weight_inverse_exists s s' h).smul _, fun s => ?_⟩
  have h := sum_scaling_zmod p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (proportional_entries_from p s) (onepoint_image_finset_probabilistic_independence_bounds (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (frobenius_lift_fixed_point p i s).1, ← lattice_map_compat] at h
  rw [← hL.lift_to_non_T_sigma s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem step_one_is_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K) (fun v => step_function_structure_entropy_decomposition_determinant.lift_equiv (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have h_lambda_nonneg_3 : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := sum_step_monotone p (onepoint_image_finset_probabilistic_independence_bounds K) (fun v => step_function_structure_entropy_decomposition_determinant.lift_equiv (Λ' v)) (fun v => step_function_structure_entropy_decomposition_determinant.lift_equiv (Λ v)) s
      (fun v _ a => by
    by_cases boolean_component_weight : v = ((1 : K) : OnePoint K) <;> simp only [Λ', boolean_component_weight, ↓reduceIte, step_function_structure_entropy_decomposition_determinant.indicator_step_value] <;>
      split_ifs <;> simp) 1
  rw [sum_subset_zero_ext p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [onepoint_image_finset_probabilistic_independence_bounds, Finset.insert_subset_iff])
    (fun v boolean_component_weight hv' =>
        by simp_all [onepoint_image_finset_probabilistic_independence_bounds, Λ', step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero]), sum_pair_2 p _ s (by simp), step_function_structure_entropy_decomposition_determinant.add_step_in_D] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← h_lambda_nonneg_3.1, ← h_lambda_nonneg_3.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [step_function_structure_entropy_decomposition_determinant.indicator_step_value, hc1]
  · norm_num [step_function_structure_entropy_decomposition_determinant.indicator_step_value, hc1]

variable (hM : M.lift_sum_formula = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem step_one_equals (s : OnePoint K) :
    limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K) (fun v => step_function_structure_entropy_decomposition_determinant.lift_equiv (row_update_single M v)) s = (step_function_structure_entropy_decomposition_determinant.lift_equiv (row_update_single M s)).translate_step 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : row_update_single M (0 : K) ⊔ row_update_single M .infty = ⊤ := valued_complete_lattice.val_ge_diameter_eq_top (le_of_eq (by
    have := valued_lattice.val_add_modular (row_update_single M (0 : K)) (row_update_single M .infty)
    rw [flat_subspaces_at_distinct_points_are_trivial h0, valued_complete_lattice.val_bot, add_zero] at this
    rw [this]
    change (lift_additivity_formula M).lift_sum_formula = theta_log_map (row_update_single M _) + theta_log_map (row_update_single M _)
    rw [derived_module_dimension_one hM, flat_subspace_measure_half hM, flat_subspace_measure_half hM]
    norm_num))
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_3 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
    split_ifs with h1 h2
    · rw [← step_one_is_top p top s]
      exact (limit_of_frobenius_twists p _ _ s).anti (by linarith : a ≤ 1)
    · have := subspace_bound_via_finset_step p (onepoint_image_finset_probabilistic_independence_bounds K) (row_update_single M) (X := identity_submodule M) (fun v _ => le_rfl) s
      rw [onepoint_image_card_eq_k] at this
      exact le_trans this ((limit_of_frobenius_twists p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [sum_component, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, Finset.sum_congr rfl fun v _ => step_function_structure_entropy_decomposition_determinant.step_mean_eq_val _]
    change ∑ v ∈ onepoint_image_finset_probabilistic_independence_bounds K, theta_log_map (row_update_single M v) = theta_log_map (row_update_single M s) + 1 * (lift_additivity_formula M).lift_sum_formula
    simp [flat_subspace_measure_half hM, derived_module_dimension_one hM]
    norm_num

omit hM in
def cross_rel (M : finite_strict_complete_distance.{0} K) (s : OnePoint K) : filtration_structure_filtration_weight_decomposition (lift_additivity_formula M) := unit_factor_two (row_update_single M s)

omit [IsAlgClosed K] in
theorem lattice_distinct_points_disjoint {s s' : OnePoint K} (h : s ≠ s') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (cross_rel M s) (cross_rel M s') :=
  transform_disjoint_meets_condition (L := lattice_relation_data (lift_additivity_formula M)) (derived_module_dimension_one hM) (flat_subspace_measure_half hM s) (flat_subspace_measure_half hM s') (flat_subspaces_at_distinct_points_are_trivial h)

theorem satisfies_property_one_point_lattice_measure_convolution : separated_section_structure p (cross_rel M) := by
  refine ⟨fun s s' h => lattice_distinct_points_disjoint hM ((proportional_entries_from p).injective.ne h), fun s => ?_⟩
  change limit_of_frobenius_twists p (onepoint_image_finset_probabilistic_independence_bounds K) (fun v => (step_function_structure_entropy_decomposition_determinant.lift_equiv (row_update_single M v)).translate_step (-(1 / 2))) _ = _
  rw [sum_linear_map, step_one_equals p hM, step_function_structure_entropy_decomposition_determinant.step_add_compose, Finset.sum_const, onepoint_image_card_eq_k]
  simp only [cross_rel, unit_factor_two]
  norm_num

omit [IsAlgClosed K] in
theorem independent_family_one_point_lattice_measure_convolution : Indep (Set.range ((linear_map_def M).app Unit)) {U | ∃ s a, U = (cross_rel M s).step a} := by
  refine indep_under_quadratic_extension hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [cross_rel, step_of_transform_eval]
  split_ifs
  · exact fun x _ => by simp
  · exact flat_subspace_stable_under_endomorphism f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem one_point_compatibility (s s' : OnePoint K) (x : filtration_structure_filtration_weight_decomposition M) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (cross_rel M s) (cross_rel M s') (lift_filter_from_submodule (linear_map_def M) rank_preserved_under_base_change x) := fun a => by
  have h t : val ((linear_map_def M).app Unit (x.step a) ⊓ row_update_single M t) =
      val ((linear_map_def M).app Unit (x.step a)) / 2 := by
    have := indep_subspaces_measure_multiplicative (S := (linear_map_def M).app Unit (x.step a)) (T := row_update_single M t) (independent_family_one_point_lattice_measure_convolution hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [cross_rel, step_of_transform_eval]; norm_num⟩
    rw [flat_subspace_measure_half hM] at this
    change theta_log_map _ = theta_log_map _ / 2
    rw [this]
    ring
  exact transform_pair_meets_condition (h s) (h s')
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
