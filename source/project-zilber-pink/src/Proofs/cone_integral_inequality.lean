module
public import Proofs.cone_convolution_energy
public import Proofs.cone_measurable_integral
public import Proofs.measure_inequality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone.cone_convolution_energy additive_combinatorics_sieve.difference_operator_inequalities

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

private theorem cone_base_case : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem cone_integral_linearity {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f - θ • x)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p y) + θ * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p x) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p y) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have i_two_ge_one := rep_mul_integrable (p := p) (bounded_lift_in_cone (p := p) hd hdb).1 (bounded_lift_in_cone (p := p) hy hyb).1
  have inv_gamma_mul_eq_one := rep_mul_integrable (p := p) (bounded_lift_in_cone (p := p) hx hxb).1 (bounded_lift_in_cone (p := p) hy hyb).1
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul, ← integral_add i_two_ge_one (inv_gamma_mul_eq_one.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem cone_indicator_identity {U : Set ℝ} (hUI : U ⊆ support_interval p) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (U.indicator 1)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (indicator_nnreal_module_map_teichmuller U)) = integral_single p (indicator_nnreal_module_map_teichmuller U) := by
  unfold inner_product_module_map_teichmuller integral_single
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]


theorem cone_main_inequality_cone_evaluation_decomposition_2 (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (computable_bound_existence_established : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (pred_trace : ∀ μ ∈ U, t ≤ r μ) :
    m * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p r) (indicator_nnreal_module_map_teichmuller U) + t * integral_single p (indicator_nnreal_module_map_teichmuller U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (mollifier_function_construction S n (truncate_at_j n r) L) (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  have h_reg_cond := cone_relation.lin_indep_pair_nonzero hE hF
  have hL : proper_analytic_action_data L := proper_analytic_action_data.prod_fst_x h_reg_cond
  have hL' : proper_analytic_action_data L' := proper_analytic_action_data.snd h_reg_cond
  have hgm : Measurable (indicator_nnreal_module_map_teichmuller U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, indicator_nnreal_module_map_teichmuller U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_ideal_factor hμ).2
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]⟩
  have h_witness_39 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using pred_trace μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with h_diff_def
  have hdm : Measurable d := hr.sub (h_witness_39.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := computable_bound_existence_established
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := integrability_of_bounded_measurable (n := n) h_witness_39 h1b
  have hxt : decreasing_truncated_sequence_prop n (t • truncate_at_j n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := integrability_of_bounded_measurable (n := n) hdm hdb
  have hsplit : truncate_at_j n r = t • truncate_at_j n (U.indicator 1) + truncate_at_j n d := by
    funext i μ
    simp only [truncate_at_j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [h_diff_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ ∧
      truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) (i + 1) μ ≤ truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ := by
    intro i μ _
    simp only [truncate_at_j]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have h_prod_bound : ∀ w, (m : ℝ) * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p r) (indicator_nnreal_module_map_teichmuller U) - t * integral_single p (indicator_nnreal_module_map_teichmuller U)) ≤
      fin_sum_inclusion (mollifier_function_construction S n (truncate_at_j n d) L)
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) := by
    intro w
    have h := cone_sup_lower_bound_general S hd cone_base_case hb he hint hE hF w
    rw [cone_at_zero_is_zero S hL', op_zero_right, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i - truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i)) = 0 := by
      intro i _
      have h0 : truncate_at_j n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, at_zero_is_zero_cone_convolution_energy, cone_dist_symm, cone_dist_zero_right]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := cone_integral_linearity (p := p) t hr computable_bound_existence_established h_witness_39 h1b hgm hgb hle
    rw [cone_indicator_identity hUI, projection_idempotent_on_subset hUI] at hsub
    unfold inner_product_of_Z_up
    have hs : ∀ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j n d i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i)) =
        if i < m then inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p d) (indicator_nnreal_module_map_teichmuller U) else 0 := by
      intro i hi
      have opaque_X_property_from_group_data : i < n := Finset.mem_range.1 hi
      simp only [truncate_at_j, opaque_X_property_from_group_data, ite_true]
      split_ifs
      · rw [projection_idempotent_on_subset hUI]
      · rw [at_zero_is_zero_cone_convolution_energy, cone_dist_zero_right]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, h_diff_def]
    rw [← hsub]
    ring
  set ξ := cone_normalized_average S n N U m E₁ E₂ with h_xi_def
  have h_pos_n : 0 < N.card := by omega
  have valuation_bound_submodule_2 : (0 : ℝ) < N.card := by exact_mod_cast h_pos_n
  have hsum : (N.card : ℝ) * ((m : ℝ) * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p r) (indicator_nnreal_module_map_teichmuller U) - t * integral_single p (indicator_nnreal_module_map_teichmuller U))) ≤
      ∑ w ∈ N, fin_sum_inclusion (mollifier_function_construction S n (truncate_at_j n d) L)
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => fin_sum_inclusion (mollifier_function_construction S n (truncate_at_j n d) L)
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w)) _ (fun w _ => h_prod_bound w)
    simpa [nsmul_eq_mul] using h
  have hgen := cone_sum_bound_by_norm S hW hU hUI hm hk hE (mollifier_function_construction S n (truncate_at_j n d) L)
  have h_ratio_well_def : (m : ℝ) * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p r) (indicator_nnreal_module_map_teichmuller U) - t * integral_single p (indicator_nnreal_module_map_teichmuller U)) ≤
      fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (mollifier_function_construction S n (truncate_at_j n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p r) (indicator_nnreal_module_map_teichmuller U) - t * integral_single p (indicator_nnreal_module_map_teichmuller U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, fin_sum_inclusion (mollifier_function_construction S n (truncate_at_j n d) L)
          (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr valuation_bound_submodule_2).le
    rw [← mul_assoc, inv_mul_cancel₀ valuation_bound_submodule_2.ne', one_mul] at h2
    exact h2.trans hgen
  have construction_bound := additive_combinatorics_sieve.difference_operator_inequalities.main_measure_inequality S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF ht
  have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.height_subadditivity_limit ξ (proportional_entries_from (K := positive_valuation_set p) p v) (t • mollifier_function_construction S n (truncate_at_j n (U.indicator 1)) L)
    (mollifier_function_construction S n (truncate_at_j n d) L)
  rw [hsplit, P_additive_on_kernel S hxt hd hL, cone_construction_smul S hx t hL]
  nlinarith [height_product_bound_height_invariance_and_dependence, h_ratio_well_def, construction_bound]

end additive_combinatorics_sieve.Cone
