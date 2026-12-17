module

public import Proofs.bounded_measurable_valuations
public import Proofs.star_decomposition_domination
import Proofs.inner_product_convergence
import Proofs.measurable_scaling_level_sets
import Proofs.gauss_sum_one_point_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace measure_supported_on_interval_with_add_smul_inner_product_axioms
open full_equivalence_data inner_product_convergence
variable [IsAlgClosed K] (hM : M.top_val = 1) {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)
include hM
private theorem property_holds_for_subset (γ : bounded_measurable_function) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.mk_word n) :
    (B.invariant_extends_to_all_levels (γ.on hA)).is_extremal_condition := by
  have convolution_identity_D := (B.indicator_is_extremal A (bounded_measurable_function.to_nnreal_instance.on hA) fun _ => rfl).integer_power_smul_preserves hM n
  refine convolution_identity_D.congr hM (equiv_symm_inner_product_convergence (B.smul_preserved_under_map fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem property_holds_for_disjoint_union (γ : bounded_measurable_function) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.invariant_extends_to_all_levels (γ.on hA)).is_extremal_condition) (h₂ : (B.invariant_extends_to_all_levels (γ.on hA')).is_extremal_condition) :
    (B.invariant_extends_to_all_levels (γ.on (hA.union hA'))).is_extremal_condition := by
  refine is_extremal_condition.eval_finset_sum_valuation_height_bounds_5 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.up_n_eq_low_iff]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem property_holds_for_finite_bunion (γ : bounded_measurable_function) (s : Finset ℤ) :
    (B.invariant_extends_to_all_levels (γ.on (s.measurableSet_biUnion fun n _ => γ.scaling_level_set_measurable n))).is_extremal_condition := by
  induction s using Finset.induction_on with
  | empty => exact B.property_holds_for_subset hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.scaling_level_set_measurable n
    have h := B.property_holds_for_disjoint_union hM γ hs ((γ.scaling_level_set_measurable n).diff hs) Set.disjoint_sdiff_right ih
      (B.property_holds_for_subset hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem asymptotic_membership_implies_convergence (γ : bounded_measurable_function) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    structure_good_function (fun n => B.invariant_extends_to_all_levels (γ.on (hA n))) (B.invariant_extends_to_all_levels γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.linear_gaussian_integrable γ γ)
      (fun n => .of_forall fun μ => ?_) (B.ae_mem_Ico_one_p.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [bounded_measurable_function.on, hμ, mul_self_nonneg]
      · simp [bounded_measurable_function.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [bounded_measurable_function.on, hn, h]
      · exact h.mono fun n hn => by simp [bounded_measurable_function.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.rep_distance_squared _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.rep_distance_squared _ _).2, Real.sqrt_sq dist_nonneg]
theorem property_holds_for_power_level_sets (γ : bounded_measurable_function) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.invariant_extends_to_all_levels γ).is_extremal_condition := by
  have lim := B.asymptotic_membership_implies_convergence γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.scaling_level_set_measurable n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact is_extremal_condition.le_of_seq_limit hM (fun N => B.property_holds_for_finite_bunion hM γ _) lim.1 lim.2
theorem property_holds_for_pairwise_distance_and_global_maps (γ : bounded_measurable_function) : (B.invariant_extends_to_all_levels γ.ceil_power_op).is_extremal_condition := B.property_holds_for_power_level_sets hM _ fun _ => γ.first_is_zero_or_power_of_p
theorem star_one_eq_smul_two (γ : bounded_measurable_function) (s) :
    (B.invariant_extends_to_all_levels γ).star 1 (onepoint_embedding_zmodp_to_k p s) = (B.invariant_extends_to_all_levels ((γ.op_a.add γ.op_b).smul 2)).midpoint_def s := by
  have smul := fun c (δ : bounded_measurable_function (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : bounded_measurable_function (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.invariant_extends_to_all_levels δ) (c • B.invariant_extends_to_all_levels δ') := fun h => (B.le_preserved_under_map (γ' := .smul _ _) h).congr (equiv_refl_inner_product_convergence _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.op_a.smul 2) (.add _ _) fun _ => rfl
  have hW' : good_tuple_structure_growth_sequence_moments (B.invariant_extends_to_all_levels (γ.ceil_power_op.smul 2)) (B.invariant_extends_to_all_levels (γ.op_b.smul 2)) _ :=
    B.add_preserved_under_map (h_bounded_meas := (γ.smul (p + 1)).add (γ.op_a.smul 2)) fun _ => γ.linear_combination_of_decomposition_components
  have greedy_orthogonal_outside : f_zero_distance (B.invariant_extends_to_all_levels (γ.op_b.smul 2)) (B.invariant_extends_to_all_levels (γ.op_a.smul 2)) = 0 := by
    rw [B.up_n_eq_low_iff]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.op_b.1 μ : ℝ≥0) * (2 * γ.op_a.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.times_eq_zero, mul_zero, NNReal.coe_zero]
  rw [star_one_decomposition_bounded_linear_combination_extremality hM (B.property_holds_for_pairwise_distance_and_global_maps hM γ) (B.le_preserved_under_map fun _ => γ.gamma_first_le_first) (le fun _ => γ.ceil_lam_upper_bound)
    (le fun _ => γ.two_le_p_plus_two_bounded_measurable_valuations_3) (le fun μ _ => γ.two_le_p_plus_two_bounded_measurable_valuations_2 μ) (B.Le_implies_mem _ _) greedy_orthogonal_outside
    (between_respects_eqv hW (smul _ _) (equiv_refl_inner_product_convergence _) (equiv_refl_inner_product_convergence _)) (between_respects_eqv hW' (smul _ _) (equiv_refl_inner_product_convergence _) (equiv_refl_inner_product_convergence _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).midpoint_def s).symm
theorem S_squared_eq_gamma (γ : bounded_measurable_function) : (B.invariant_extends_to_all_levels γ).S ^ 2 = γ.main_integral B.m := by
  rw [← full_equivalence_data.one_smul_eq_bounded_linear_combination_extremality_2 (B.invariant_extends_to_all_levels γ), ← norm_of_star_equals_S hM _ 1 (onepoint_embedding_zmodp_to_k p OnePoint.infty), B.star_one_eq_smul_two hM, norm_at_s_squared_formula,
    ← bilinear_form_self_eq_sq, B.up_n_eq_low_iff, ← integral_div]
  refine B.integral_congr_on_Ico fun μ hμ => ?_
  rw [← γ.sum_squared_eq_difference_squared hμ]
  change ((2 * (γ.op_a.1 μ + γ.op_b.1 μ) : ℝ≥0) * (2 * (γ.op_a.1 μ + γ.op_b.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem equidistant_implies {γ δ : bounded_measurable_function} (hδ : (B.invariant_extends_to_all_levels δ).is_extremal_condition) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - bounded_measurable_function.ceil_power_scale p (γ.1 μ) μ) ^ 2) :
    good_pair_structure_bounded_linear_combination_extremality (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels δ) := by
  refine ⟨B.Le_implies_mem γ δ, hδ, (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) dist_nonneg).1 ?_⟩
  change (B.invariant_extends_to_all_levels γ).S ^ 2 = distance_p1X_2L _ _ ^ 2
  have e : γ.main_integral B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_congr_on_Ico fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.S_squared_eq_gamma hM, distance_squared_formula_bounded_linear_combination_extremality_2 (B.Le_implies_mem γ δ), e, integral_linear_combination_squared_pairwise_distance_and_global_maps, bilinear_form_self_eq_sq, bilinear_form_self_eq_sq]
  ring
theorem boundary_distance_is_polynomial_function (γ : bounded_measurable_function) : good_pair_structure_bounded_linear_combination_extremality (B.invariant_extends_to_all_levels γ) (B.invariant_extends_to_all_levels γ.ceil_power_op) :=
  B.equidistant_implies hM (B.property_holds_for_pairwise_distance_and_global_maps hM γ) fun _ hμ => by rw [γ.first_component_eq_scaled_valuation hμ]
set_option linter.unusedSectionVars false in
theorem squared_opaque_function_equals_half_measure (γ : bounded_measurable_function) (i) : poly_resultant (B.tag_of γ.op_a γ.op_b i) ^ 2 = γ.main_integral B.m / 2 := by
  rw [mixed_pair_norm_squared, bounded_measurable_function.main_integral, ← integral_div]
  exact B.integral_congr_on_Ico fun μ hμ => by rw [← γ.minus_eq_difference hμ]; ring
theorem distance_between_scaled_constants {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    good_pair_structure_bounded_linear_combination_extremality (B.invariant_extends_to_all_levels (bounded_measurable_function.const l).ceil_power_op) (B.invariant_extends_to_all_levels (bounded_measurable_function.const l').ceil_power_op) := by
  refine B.equidistant_implies hM (B.property_holds_for_pairwise_distance_and_global_maps hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [bounded_measurable_function.first_component_eq_scaled_valuation _ hμ, bounded_measurable_function.first_component_eq_scaled_valuation _ hμ]
  simp only [bounded_measurable_function.const]
  rw [bounded_measurable_function.floor_padic_idempotent (t := l) h0 hμ0]
  rcases bounded_measurable_function.floor_padic_nearby_values (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem squared_opaque_function_integral_formula (l : ℝ≥0) (hl : 0 < l) : poly_resultant (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [norm_of_star_equals_S hM, ← (B.const_smul_eqv l).S hM, B.S_squared_eq_gamma hM]
  simp only [bounded_measurable_function.main_integral, bounded_measurable_function.const, bounded_measurable_function.ceil_power_scale, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end measure_supported_on_interval_with_add_smul_inner_product_axioms

end entropy_decomposition_determinant.probabilistic_independence_bounds
