module
public import Proofs.cone_entropy_bound
public import Proofs.teichmuller_cone_independence
public import Proofs.cone_convolution_energy
public import Proofs.cone_integral_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem cone_lower_bound_with_r (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ support_interval p, r ≤ a (n - 1) μ) (h_basis_ext : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c m)) (indicator_nnreal_module_map_teichmuller U) +
        r * integral_single p (indicator_nnreal_module_map_teichmuller U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_normalized_average S n N U m E₁ E₂) := by
  classical
  have h_reg_cond := cone_convolution_energy.cone_relation.lin_indep_pair_nonzero hE hF
  have hL : proper_analytic_action_data L := proper_analytic_action_data.prod_fst_x h_reg_cond
  have hL' : proper_analytic_action_data L' := proper_analytic_action_data.snd h_reg_cond
  have hi : Indep L L' := proper_analytic_action_data.indep_2 h_reg_cond
  have hβ := cone_constant_subtraction_decomposition.constant_sequence_has_property n r
  have ha' := cone_constant_subtraction_decomposition.cone_subtract_preserves_property ha r
  have hb := cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ ∧
      truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) (i + 1) μ ≤ truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ := by
    intro i μ _
    simp only [truncate_at_j]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : mollifier_function_construction S n a L = mollifier_function_construction S n (truncate_at_j n (fun _ : ℝ => r)) L ⊞₂ mollifier_function_construction S n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a) L := by
    rw [← P_additive_on_kernel S hβ ha' hL]
    exact congrFun (cone_eq_of_coefficients_agree S fun i μ hμ => cone_constant_subtraction_decomposition.cone_decomposition_identity ha hra i μ hμ) L
  have norm_nonneg_z : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.cone_nonempty_and_members_in_E hL).2 _ (cone_construction_forms_cone S hβ (E := L))
  have fx' := (S.cone_nonempty_and_members_in_E hL).2 _ (cone_construction_forms_cone S ha' (E := L))
  have h_bound_8 := (S.cone_nonempty_and_members_in_E hL).2 _ (cone_construction_forms_cone S ha (E := L))
  have successor_x := (S.cone_nonempty_and_members_in_E hL').2 _ (cone_construction_forms_cone S norm_nonneg_z (E := L'))
  have h_exists_3 := (S.cone_nonempty_and_members_in_E hL').2 _ (cone_construction_forms_cone S hc (E := L'))
  rw [hA] at h_bound_8
  have h_final_property := (pythagorean_indep_families hi fx.1 fx'.1 h_bound_8.1 fx.2 fx'.2 successor_x.2 h_exists_3.2).2.2
  rw [cone_at_zero_is_zero S hL', op_zero_right, midpoint_zero_left] at h_final_property
  have hsplit : mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L' = mollifier_function_construction S n (truncate_at_j n (fun _ : ℝ => r)) L ⊞₂
      (mollifier_function_construction S n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a) L ⊞₂ mollifier_function_construction S n c L') := by
    rw [hA, h_final_property]
  have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := cone_normalized_average S n N U m E₁ E₂) (s := proportional_entries_from (K := positive_valuation_set p) p v)
    (z := mollifier_function_construction S n (truncate_at_j n (fun _ : ℝ => r)) L) (z' := mollifier_function_construction S n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a) L ⊞₂ mollifier_function_construction S n c L')
  have h_reindex := cone_main_lower_bound S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := cone_sum_bound_by_norm S hW hU hUI hm hk hE (mollifier_function_construction S n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a) L ⊞₂ mollifier_function_construction S n c L')
  have h_pos_n : 0 < N.card := by omega
  have valuation_bound_submodule_2 : (0 : ℝ) < N.card := by exact_mod_cast h_pos_n
  have hsum : (N.card : ℝ) * (inner_product_of_Z_up p n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) +
      ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_constant_subtraction_decomposition.cone_subtract_constant n r a i ⊓ c i))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i - truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i))) ≤
      ∑ w ∈ N, fin_sum_inclusion (mollifier_function_construction S n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a) L ⊞₂ mollifier_function_construction S n c L')
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => fin_sum_inclusion (mollifier_function_construction S n (cone_constant_subtraction_decomposition.cone_subtract_constant n r a) L ⊞₂ mollifier_function_construction S n c L')
        (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w)) _
      (fun w _ => cone_sup_lower_bound_general S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have h_ratio_well_def := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr valuation_bound_submodule_2).le
  rw [← mul_assoc, inv_mul_cancel₀ valuation_bound_submodule_2.ne', one_mul] at h_ratio_well_def
  have h_bit_decode_eq := cone_constant_subtraction_decomposition.cone_integral_full_decomposition hW hU hUI ha hc hm hra h_basis_ext
  rw [hsplit]
  linarith [height_product_bound_height_invariance_and_dependence, h_reindex, hgen, h_ratio_well_def, h_bit_decode_eq]


theorem cone_lower_bound_with_theta (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_ideal_factor : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    {v : OnePoint (ZMod p)} (boolean_component_weight : v ∉ N) {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c m)) (indicator_nnreal_module_map_teichmuller U) +
        θ * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      martingale_type_via_monotone_linear_growth.derivation_image (proportional_entries_from (K := positive_valuation_set p) p v) (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_normalized_average S n N U m E₁ E₂) := by
  rw [cone_constant_subtraction_decomposition.cone_integral_sum_identity hW hU hUI ha hc hm]
  exact cone_interpolation_bound S hW hU hUI hlo h_ideal_factor hm hk hE boolean_component_weight hF ha hc hac hθ norm_bound_hypothesis


end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
