module

public import Proofs.bounded_measurable_functions
public import Proofs.star_decomposition_domination
import Proofs.inner_product_convergence
import Proofs.bounded_measurable_valuations
import Proofs.zmod_gauss_sum_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace hilbert_space_like_structure
open full_equivalence_data inner_product_convergence
variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1) {X : full_equivalence_data a} (B : hilbert_space_like_structure X)
include hM
private theorem measurable_set_on_property (γ : bounded_measurable_function) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.zmod_char_group_homomorphism n) : (B.is_orthogonal_to_span_generalized (γ.on hA)).is_extremal_condition := by
  refine ((B.indicator_is_extremal A _ fun _ => rfl).scalar_mul_nnreal_preserves_property hM n).congr hM
    (equiv_symm_inner_product_convergence (B.smul_preserved_under_map (γ := (bounded_measurable_function.identity_is_polynomial_growth (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem finite_union_on_property (γ : bounded_measurable_function) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.zmod_char_group_homomorphism n)) : (B.is_orthogonal_to_span_generalized (γ.on hs)).is_extremal_condition := by
  induction s using Finset.induction_on with
  | empty =>
    refine (zero_scalar_mul_preserves_property hM (B.is_orthogonal_to_span_generalized γ)).congr hM (equiv_symm_inner_product_convergence (B.smul_preserved_under_map fun μ _ => ?_))
    simp [bounded_measurable_function.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.scaling_level_set_measurable n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.zmod_char_group_homomorphism n ∩ ⋃ m ∈ s, γ.zmod_char_group_homomorphism m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := bounded_measurable_function.p_is_greater_than_one (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => is_extremal_condition.height_sum_le_bounded_arithmetic_instances_3 hM (B.additive_on_support (γ := γ.on (γ.scaling_level_set_measurable n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (measurable_set_on_property hM B γ _ subset_rfl) (ih _)
    rw [B.invariant_2, ← integral_zero ℝ ℝ]
    refine B.integral_congr_on_Ico fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.zmod_char_group_homomorphism n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem ae_convergence_on_sequence (γ : bounded_measurable_function) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    structure_good_function (fun n => B.is_orthogonal_to_span_generalized (γ.on (hA n))) (B.is_orthogonal_to_span_generalized γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.measure_ae_in_interval.mono fun μ hμ => ?_)
    (B.measure_ae_in_interval.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.integral_distance_squared_formula (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.integral_distance_squared_formula (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | homogeneous_form_eval_diophantine_approximation_main_2
    · simp [bounded_measurable_function.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (homogeneous_form_eval_diophantine_approximation_main_2.mono fun n hn => by simp [bounded_measurable_function.on, hn])
theorem dyadic_support_implies_property (γ : bounded_measurable_function)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.is_orthogonal_to_span_generalized γ).is_extremal_condition := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.scaling_level_set_measurable n
  have hl := ae_convergence_on_sequence B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact is_extremal_condition.approx_limit_filtration_pair_tov_chain_3 hM (fun N => finite_union_on_property hM B γ _ _) hl.1 hl.2
theorem canonical_on_has_property (γ : bounded_measurable_function) : (B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3).is_extremal_condition :=
  dyadic_support_implies_property hM B γ.nat_ceil_bound_bounded_arithmetic_instances_3 fun _ => γ.val_zero_or_p_power
theorem star_multiplicative_identity (γ : bounded_measurable_function) (s) :
    (B.is_orthogonal_to_span_generalized γ).star 1 (proportional_entries_from p s) = (B.is_orthogonal_to_span_generalized ((γ.op_a.add γ.op_b).smul 2)).half_sum_def s := by
  have le : ∀ {δ δ' : bounded_measurable_function} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.is_orthogonal_to_span_generalized δ) (c • B.is_orthogonal_to_span_generalized δ') := fun {δ δ' c} h =>
    (B.le_of_pointwise_le_on_support (γ' := δ'.smul c) h).congr (eqv_is_reflexive _) (B.smul_preserved_under_map fun _ _ => rfl)
  rw [(B.additive_on_support (γ := γ.op_b.smul 2) (γ' := γ.op_a.smul 2) (h_bounded_meas := (γ.op_a.add γ.op_b).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).half_sum_def s]
  refine star_one_decomposes_as_sum hM (canonical_on_has_property hM B γ) (B.le_of_pointwise_le_on_support fun _ => γ.gamma_le_ceil_power_op)
    (le fun _ => γ.val_le_p_mul_val) (le fun _ => γ.two_le_p_plus_two_bounded_measurable_valuations_5) (le fun μ _ => γ.two_le_p_plus_two_bounded_measurable_valuations_4 μ)
    (B.sub_right_in _ _) ?_ (respects_eqv (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (eqv_is_reflexive _) (eqv_is_reflexive _))
    (respects_eqv (B.additive_on_support (γ := γ.nat_ceil_bound_bounded_arithmetic_instances_3.smul 2) (γ' := γ.op_b.smul 2)
      (h_bounded_meas := (γ.smul ((p : ℝ≥0) + 1)).add (γ.op_a.smul 2)) fun _ => γ.rho_decomposition_unique)
      (B.smul _ _ _ fun _ => rfl) (eqv_is_reflexive _) (eqv_is_reflexive _)) s
  rw [B.invariant_2, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.op_b.1 μ : ℝ≥0) : ℝ) * ((2 * γ.op_a.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.product_zero_bounded_measurable_valuations, mul_zero, NNReal.coe_zero]
theorem squared_operator_identity (γ : bounded_measurable_function) : (B.is_orthogonal_to_span_generalized γ).S ^ 2 = γ.integral_quadratic_expression B.m := by
  rw [full_equivalence_data.S, show (OnePoint.infty : OnePoint K) = proportional_entries_from p OnePoint.infty by simp [proportional_entries_from],
    star_multiplicative_identity hM B, norm_squared_half_of_f_zero, ← tendsto_inner_diag, B.invariant_2, bounded_measurable_function.integral_quadratic_expression, ← integral_div]
  refine B.integral_congr_on_Ico fun μ hμ => ?_
  dsimp only [bounded_measurable_function.smul, bounded_measurable_function.add]
  push_cast
  linear_combination 2 * γ.sum_sq_eq_expr_sq hμ
private theorem quadratic_approximation_equivalence {γ δ : bounded_measurable_function} (hδ : (B.is_orthogonal_to_span_generalized δ).is_extremal_condition) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - bounded_measurable_function.ceil_power_scale p (γ.1 μ) μ) ^ 2) :
    good_pair_structure_bounded_linear_combination_extremality (B.is_orthogonal_to_span_generalized γ) (B.is_orthogonal_to_span_generalized δ) := by
  refine ⟨B.sub_right_in γ δ, hδ, (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) dist_nonneg).1 ?_⟩
  have hx : γ.integral_quadratic_expression B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [bounded_measurable_function.integral_quadratic_expression, ← integral_div]
    exact B.integral_congr_on_Ico fun μ hμ => by rw [← h μ hμ]; ring
  change (B.is_orthogonal_to_span_generalized γ).S ^ 2 = val_power_bound (B.is_orthogonal_to_span_generalized γ) (B.is_orthogonal_to_span_generalized δ) ^ 2
  rw [squared_operator_identity hM B, hx, B.inner_product_expansion_pairwise_distance_and_global_maps, distance_squared_formula_bounded_linear_combination_extremality_3 (B.sub_right_in γ δ), ← tendsto_inner_diag, ← tendsto_inner_diag]
  ring
theorem galois_weighted_step_pair_satisfies_good_p (γ : bounded_measurable_function) : good_pair_structure_bounded_linear_combination_extremality (B.is_orthogonal_to_span_generalized γ) (B.is_orthogonal_to_span_generalized γ.nat_ceil_bound_bounded_arithmetic_instances_3) :=
  quadratic_approximation_equivalence hM B (canonical_on_has_property hM B γ) fun μ hμ => by rw [γ.gamma_round_eq hμ]
set_option linter.unusedSectionVars false in
theorem squared_value_equals_measure_half (γ : bounded_measurable_function) (i) : p_adic_norm_formula (B.tag_of γ.op_a γ.op_b i) ^ 2 = γ.integral_quadratic_expression B.m / 2 := by
  rw [B.norm_squared_equals_integral_of_difference, bounded_measurable_function.integral_quadratic_expression, ← integral_div]
  exact B.integral_congr_on_Ico fun μ hμ => by rw [← γ.diff_eq_expr hμ]; ring
theorem const_pair_relation_strict {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    good_pair_structure_bounded_linear_combination_extremality (B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l).nat_ceil_bound_bounded_arithmetic_instances_3) (B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l').nat_ceil_bound_bounded_arithmetic_instances_3) := by
  refine quadratic_approximation_equivalence hM B (canonical_on_has_property hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [bounded_measurable_function.gamma_round_eq _ hμ, bounded_measurable_function.gamma_round_eq _ hμ]
  dsimp only [bounded_measurable_function.const]
  rw [bounded_measurable_function.round_idempotent_bounded_measurable_valuations hl hμ0]
  rcases bounded_measurable_function.round_nearby_values (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem star_squared_integral_formula (l : ℝ≥0) (hl : 0 < l) : p_adic_norm_formula (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [star_scaling_law_bounded_linear_combination_extremality_3 hM X l, ← (B.const_smul_eqv l).star hM]
  change (B.is_orthogonal_to_span_generalized (bounded_measurable_function.const l)).S ^ 2 = _
  rw [squared_operator_identity hM B, bounded_measurable_function.integral_quadratic_expression]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [bounded_measurable_function.const]; rw [bounded_measurable_function.ceil_power_scale, ite_eq_right (by exact_mod_cast hl.ne')])
end hilbert_space_like_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
