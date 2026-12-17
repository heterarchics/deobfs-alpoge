module

public import Proofs.independent_submodule_measures
import Proofs.lattice_valuation_preservation

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
open normed_smul_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem one_point_map_respects_coelement (a : ZMod p) : onepoint_embedding_zmodp_to_k (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_zero_in_zmod : onepoint_embedding_zmodp_to_k (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [one_point_map_respects_coelement, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_one_in_zmod : onepoint_embedding_zmodp_to_k (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [one_point_map_respects_coelement, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem ring_hom_preserves_infinity : onepoint_embedding_zmodp_to_k (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev sl3_generators (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem three_point_set_map_eq : sl3_generators K = (sl3_generators (ZMod p)).map (onepoint_embedding_zmodp_to_k p) := by
  classical
  rw [sl3_generators, sl3_generators, Finset.map_insert, Finset.map_insert, Finset.map_singleton, ring_hom_preserves_zero_in_zmod, ring_hom_preserves_one_in_zmod, ring_hom_preserves_infinity]

theorem three_point_set_card (K : Type) [Field K] : (sl3_generators K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem scaling_preserves_property_p {L : OnePoint K → weight_support_and_adic_conditions M} (hL : separated_frobenius_compatible p L) (i : ℕ) :
    separated_frobenius_compatible p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  H_dominates_image s s' h := dist_zero_scalar_mul (hL.H_dominates_image s s' h) _
  lift_to_non_T_sigma s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := agg_scaled_by_prime_power_zmod p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (onepoint_embedding_zmodp_to_k p s) (sl3_generators (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (frobenius_fixed_point_probabilistic_independence_bounds p i s).1, ← three_point_set_map_eq] at h
    rw [← hL.lift_to_non_T_sigma s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem filtration_step_one_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (limit_of_frobenius_twists p (sl3_generators K) (fun v => step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → weight_support_and_adic_conditions M := fun v => if v = (1 : K) then 0 else step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (Λ v)
  have drop : limit_of_frobenius_twists p (sl3_generators K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← agg_pair_eq_binary_op p z s (by simp)]
    exact extend_finset_zero p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (agg_step_monotone p (sl3_generators K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, step_function_structure_entropy_decomposition_determinant.step_one_recovers, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos] using step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step (z (0 : K)) (z .infty) 1 0
    · simpa [z, step_function_structure_entropy_decomposition_determinant.step_one_recovers, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos] using step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step (z (0 : K)) (z .infty) 0 1
  · by_cases boolean_component_weight : v = (1 : K)
    · simp only [z, boolean_component_weight, ite_true, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
      split_ifs <;> simp
    · simp [z, boolean_component_weight]

variable (hM : M.top_val = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem filtration_step_one_eq (s : OnePoint K) :
    limit_of_frobenius_twists p (sl3_generators K) (fun v => step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (span_single M v)) s = (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (span_single M s)).is_unit_translation 1 := by
  have sup : span_single M (0 : K) ⊔ span_single M .infty = ⊤ := valued_complete_lattice.val_ge_diameter_eq_top <| by
    have := modular_law (span_single M (0 : K)) (span_single M .infty)
    rw [one_point_lines_trivial_intersection (by simp), val_bot_eq_zero_matroid_filtration_valuation, one_point_map_eq_half hM, one_point_map_eq_half hM] at this
    change (half_module M).top_val ≤ log_cubed_bound _
    rw [transformed_M_preserves_condition hM]
    linarith
  refine (step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (fun a => ?_) ?_).symm
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
    split_ifs with h₁ h₂
    · exact (filtration_step_one_top p sup s).ge.trans (step_function_structure_entropy_decomposition_determinant.anti _ (by linarith))
    · refine (one_point_family_bound p (sl3_generators K) (span_single M) (fun _ _ => le_rfl) s).trans (step_function_structure_entropy_decomposition_determinant.anti _ ?_)
      rw [three_point_set_card]
      push_cast
      linarith
    · exact bot_le
  · have : entropy_decomposition_determinant.top_val ((half_module M).Sub Unit) = 1 := transformed_M_preserves_condition hM
    simp only [agg_component_eq_sum, step_function_structure_entropy_decomposition_determinant.mass_add_const, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, val_unfold, one_point_map_eq_half hM, this, Finset.sum_const, three_point_set_card]
    norm_num

omit hM in
def cross_rel (M : finite_strict_complete_distance.{0} K) (s : OnePoint K) : weight_support_and_adic_conditions (half_module M) := sup_icIci_family (span_single M s)

omit [IsAlgClosed K] in
theorem lattice_distinct_points_disjoint {s s' : OnePoint K} (h : s ≠ s') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (cross_rel M s) (cross_rel M s') :=
  shifted_step_disjoint (L := matrix_over_unit (half_module M)) (transformed_M_preserves_condition hM) (one_point_map_eq_half hM s) (one_point_map_eq_half hM s') (one_point_lines_trivial_intersection h)

theorem lattice_satisfies_property_p : separated_frobenius_compatible p (cross_rel M) where
  H_dominates_image s s' h := lattice_distinct_points_disjoint hM ((onepoint_embedding_zmodp_to_k p).injective.ne h)
  lift_to_non_T_sigma s := by
    refine (agg_linear_map p (sl3_generators K) (fun v => step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (span_single M v)) (onepoint_embedding_zmodp_to_k p s) fun _ => -(1 / 2)).trans ?_
    rw [filtration_step_one_eq p hM, step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, Finset.sum_const, three_point_set_card, cross_rel, sup_icIci_family]
    norm_num

omit [IsAlgClosed K] in
theorem range_indep_steps : Indep (Set.range ((half_module_hom M).app Unit)) {U | ∃ s a, U = (cross_rel M s).step a} := by
  refine indep_half_module_lift hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [cross_rel, shifted_step_function_eval]
  split_ifs
  · exact fun _ _ => trivial
  · exact is_in_submodule f s
  · exact (sub_module_closure_inductive.bot (𝒰 := ∅) Unit).upper_range_set_is_closed (by simp)

omit [IsAlgClosed K] in
theorem meets_condition_lattices (s s' : OnePoint K) (x : weight_support_and_adic_conditions M) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (cross_rel M s) (cross_rel M s') (cone_maps_to_cone (half_module_hom M) rank_preserved_under_half_module_hom x) := fun a => by
  have meet : ∀ s, val (L := (half_module M).Sub Unit) ((half_module_hom M).app Unit (x.step a) ⊓ span_single M s) =
      val (L := (half_module M).Sub Unit) ((half_module_hom M).app Unit (x.step a)) / 2 := fun s => by
    have := indep_meet_multiplicative (range_indep_steps hM) ⟨x.step a, rfl⟩ (T := span_single M s) ⟨s, 0, by simp [cross_rel, shifted_step_function_eval]⟩
    rw [val_unfold, val_unfold, this, one_point_map_eq_half hM]
    ring
  exact shifted_step_functions (meet s) (meet s')
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
