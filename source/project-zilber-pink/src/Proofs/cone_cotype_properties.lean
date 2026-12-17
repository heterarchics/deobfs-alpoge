module
public import Proofs.spectrum_truncation_bounds
public import Proofs.cone_pair_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

def cotype_condition (p : ℕ) (γ : ℝ → ℝ≥0) : Prop :=
  Measurable γ ∧ (∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) ∧ ∀ μ ∉ support_interval p, γ μ = 0

theorem cotype_condition.add {γ γ' : ℝ → ℝ≥0} (h : cotype_condition p γ) (h' : cotype_condition p γ') : cotype_condition p (γ + γ') := by
  obtain ⟨hm, ⟨B, hB⟩, boolean_component_weight⟩ := h
  obtain ⟨hm', ⟨B', hB'⟩, hv'⟩ := h'
  refine ⟨hm.add hm', ⟨B + B', fun μ => add_le_add (hB μ) (hB' μ)⟩, fun μ hμ => ?_⟩
  simp [boolean_component_weight μ hμ, hv' μ hμ]

theorem cotype_condition.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} {t : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ t, cotype_condition p (γ i)) :
    cotype_condition p (∑ i ∈ t, γ i) := by
  classical
  revert h
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · refine ⟨?_, ⟨0, fun μ => ?_⟩, fun μ _ => ?_⟩
    · simp only [Finset.sum_empty]
      exact measurable_const
    · simp
    · simp
  · rw [Finset.sum_insert ha]
    exact cotype_condition.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cotype_condition.sub_2 {γ γ' : ℝ → ℝ≥0} (h : cotype_condition p γ) (h' : Measurable γ') : cotype_condition p (γ - γ') := by
  obtain ⟨hm, ⟨B, hB⟩, boolean_component_weight⟩ := h
  refine ⟨hm.sub h', ⟨B, fun μ => (tsub_le_self).trans (hB μ)⟩, fun μ hμ => ?_⟩
  simp [boolean_component_weight μ hμ]

theorem cone_property_indicator_subset (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) :
    cotype_condition p (indicator_nnreal_module_map_teichmuller U) := by
  exact ⟨measurable_step_function_step_function_approximation hU, ⟨p, indicator_le_nnnorm_p hW hUI⟩, fun μ hμ => indicator_zero_outside_partition fun h => hμ (hUI h)⟩

theorem cone_property_interval_smul {η l : ℝ} (h_ball_bound_2 : holds_for_small_eta η l ⊆ support_interval p) : cotype_condition p ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) := by
  have hA := property_of_transformed_function h_ball_bound_2
  have h1 : ∀ μ, interval_indicator_probabilistic_independence_bounds_3 η l μ ≤ 1 := fun μ => by
    unfold interval_indicator_probabilistic_independence_bounds_3
    by_cases hμ : μ ∈ holds_for_small_eta η l
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  refine ⟨hA.1.1.const_smul _, ⟨(lo η l).toNNReal, fun μ => ?_⟩, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_right zero_le (h1 μ)
  · simp [hA.2 μ hμ]

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ} {E₁ E₂ : saturation_set → ZMod (p ^ n)} {m : ℕ}

private def truncated_scale (m : ℕ) (d : ℝ≥0) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then γ else if i = m then d • γ else 0

private theorem truncated_scale_n_term {γ : ℝ → ℝ≥0} (hγ : cotype_condition p γ) {n m : ℕ} (hm : m < n) {d : ℝ≥0} (hd : d ≤ 1) :
    decreasing_truncated_sequence_prop n (truncated_scale m d γ) := by
  obtain ⟨hg, ⟨B, hB⟩, -⟩ := hγ
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold truncated_scale; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold truncated_scale; split_ifs
    · exact hB μ
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le hd).trans (hB μ)
    · exact zero_le
  · unfold truncated_scale; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | omega | exact le_rfl | exact zero_le | exact mul_le_of_le_one_left zero_le hd
  · unfold truncated_scale; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

private theorem truncated_scale_additive (m : ℕ) (d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    truncated_scale m d (γ + γ') = truncated_scale m d γ + truncated_scale m d γ' := by
  funext i
  simp only [Pi.add_apply]
  unfold truncated_scale
  split_ifs <;> simp [smul_add]

private theorem truncated_scale_zero (m : ℕ) (d : ℝ≥0) : truncated_scale m d 0 = 0 := by
  funext i
  unfold truncated_scale
  split_ifs <;> simp

private theorem truncated_scale_monotone {m : ℕ} {γ : ℝ → ℝ≥0} {d d' : ℝ≥0} (h : d ≤ d') (i : ℕ) (μ : ℝ) :
    truncated_scale m d γ i μ ≤ truncated_scale m d' γ i μ := by
  unfold truncated_scale
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

private theorem convex_combo_truncated_scale {m : ℕ} {γ : ℝ → ℝ≥0} {c d : ℝ≥0} (hcd : c + d = 1) :
    c • truncate_at_j m γ + d • truncate_at_j (m + 1) γ = truncated_scale m d γ := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply]
  unfold truncate_at_j truncated_scale
  split_ifs <;> first | omega | rw [← add_smul, hcd, one_smul] | simp

private theorem shift_succ_eq_truncated_scale_one (m : ℕ) (γ : ℝ → ℝ≥0) : truncate_at_j (m + 1) γ = truncated_scale m 1 γ := by
  funext i
  unfold truncate_at_j truncated_scale
  split_ifs <;> first | omega | simp

private theorem shift_eq_truncated_scale_zero (m : ℕ) (γ : ℝ → ℝ≥0) : truncate_at_j m γ = truncated_scale m 0 γ := by
  funext i
  unfold truncate_at_j truncated_scale
  split_ifs <;> first | omega | simp

private theorem bilinear_form_smul_left_cone_evaluation_decomposition (c d : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    inner_product_module_map_teichmuller p (c • γ) (d • γ') = (c : ℝ) * d * inner_product_module_map_teichmuller p γ γ' := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem quadratic_form_smul_cone_evaluation_decomposition (c : ℝ≥0) (γ γ' : ℝ → ℝ≥0) :
    l2_distance_squared p (c • γ) (c • γ') = (c : ℝ) ^ 2 * l2_distance_squared p γ γ' := by
  unfold l2_distance_squared
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem quadratic_form_zero_cone_evaluation_decomposition : l2_distance_squared p 0 0 = 0 := by
  unfold l2_distance_squared
  simp

private theorem bilinear_form_nonneg_cone_evaluation_decomposition (γ γ' : ℝ → ℝ≥0) : 0 ≤ inner_product_module_map_teichmuller p γ γ' :=
  integral_nonneg fun μ => by positivity

private theorem scaled_function_vanishes_outside_support {m : ℕ} {d : ℝ≥0} {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ support_interval p, γ μ = 0) (i : ℕ) :
    ∀ μ ∉ support_interval p, truncated_scale m d γ i μ = 0 := fun μ hμ => by
  unfold truncated_scale
  split_ifs <;> simp [h μ hμ]

private theorem inner_product_scaled_functions {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n)
    (d d' : ℝ≥0) : inner_product_of_Z_up p n (truncated_scale m d γ) (truncated_scale m d' γ') = ((m : ℝ) + (d : ℝ) * d') * inner_product_module_map_teichmuller p γ γ' := by
  unfold inner_product_of_Z_up
  have hi : ∀ i, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncated_scale m d γ i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncated_scale m d' γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) * d' else 0) * inner_product_module_map_teichmuller p γ γ' := fun i => by
    rw [restriction_of_vanishing_function (scaled_function_vanishes_outside_support hγ.2.2 i), restriction_of_vanishing_function (scaled_function_vanishes_outside_support hγ'.2.2 i)]
    unfold truncated_scale
    split_ifs
    · ring
    · rw [bilinear_form_smul_left_cone_evaluation_decomposition]
    · rw [inner_form_zero_zero]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, piecewise_sum_formula_cone_evaluation_decomposition hm]
  ring

private theorem norm_sq_scaled_functions {n m : ℕ} {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n)
    (d : ℝ≥0) : defect_log p n (truncated_scale m d γ) (truncated_scale m d γ') = ((m : ℝ) + (d : ℝ) ^ 2) * l2_distance_squared p γ γ' := by
  unfold defect_log
  have hi : ∀ i, l2_distance_squared p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncated_scale m d γ i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncated_scale m d γ' i)) =
      (if i < m then 1 else if i = m then (d : ℝ) ^ 2 else 0) * l2_distance_squared p γ γ' := fun i => by
    rw [restriction_of_vanishing_function (scaled_function_vanishes_outside_support hγ.2.2 i), restriction_of_vanishing_function (scaled_function_vanishes_outside_support hγ'.2.2 i)]
    unfold truncated_scale
    split_ifs
    · ring
    · rw [quadratic_form_smul_cone_evaluation_decomposition]
    · rw [quadratic_form_zero_cone_evaluation_decomposition]; ring
  simp_rw [hi]
  rw [← Finset.sum_mul, piecewise_sum_formula_cone_evaluation_decomposition hm]
  ring

def cone_step_function (S : zeta_measure_structure D) (n m : ℕ) (γ : ℝ → ℝ≥0) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) : W.M.F :=
  cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) γ) (truncate_at_j m γ) E₁ E₂ v

def cone_convex_combination (S : zeta_measure_structure D) (n m : ℕ) (ε : ℝ≥0) (γ : ℝ → ℝ≥0) (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  cone_construction_cone_evaluation_decomposition_2 S n (ε • truncate_at_j m γ + (1 - ε) • truncate_at_j (m + 1) γ) ((1 - ε) • truncate_at_j m γ + ε • truncate_at_j (m + 1) γ) E₁ E₂ v

private theorem cone_step_as_scaled (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    cone_step_function S n m γ E₁ E₂ v = cone_construction_cone_evaluation_decomposition_2 S n (truncated_scale m 1 γ) (truncated_scale m 0 γ) E₁ E₂ v := by
  unfold cone_step_function
  rw [shift_succ_eq_truncated_scale_one, shift_eq_truncated_scale_zero]

private theorem cone_convex_as_scaled {ε : ℝ≥0} (hε : ε ≤ 1) (γ : ℝ → ℝ≥0) (v : OnePoint (ZMod p)) :
    cone_convex_combination S n m ε γ E₁ E₂ v = cone_construction_cone_evaluation_decomposition_2 S n (truncated_scale m (1 - ε) γ) (truncated_scale m ε γ) E₁ E₂ v := by
  unfold cone_convex_combination
  rw [convex_combo_truncated_scale (add_tsub_cancel_of_le hε), convex_combo_truncated_scale (tsub_add_cancel_of_le hε)]

private theorem bracket_zero (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) : cone_construction_cone_evaluation_decomposition_2 S n 0 0 E₁ E₂ v = 0 := by
  obtain ⟨hL, -, -⟩ := single_update_comb_eq (p := p) hE v
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  rw [cone_at_zero_is_zero S hL.prod_fst_x, cone_at_zero_is_zero S hL.snd, op_zero_right]

theorem indicator_convex_combination_identity (U : Set ℝ) {ε : ℝ≥0} (hε : ε ≤ 1) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m ε) (cone_split_remainder U m ε) E₁ E₂ v = cone_convex_combination S n m ε (indicator_nnreal_module_map_teichmuller U) E₁ E₂ v := by
  rw [cone_convex_as_scaled S hε]
  rfl

theorem cone_step_additive {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_step_function S n m (γ + γ') E₁ E₂ v = cone_step_function S n m γ E₁ E₂ v ⊞₂ cone_step_function S n m γ' E₁ E₂ v := by
  rw [cone_step_as_scaled, cone_step_as_scaled, cone_step_as_scaled, truncated_scale_additive, truncated_scale_additive]
  exact cone_image_additivity S (truncated_scale_n_term hγ hm le_rfl) (truncated_scale_n_term hγ' hm le_rfl) (truncated_scale_n_term hγ hm zero_le)
    (truncated_scale_n_term hγ' hm zero_le) hE v

theorem cone_convex_additive {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_convex_combination S n m ε (γ + γ') E₁ E₂ v = cone_convex_combination S n m ε γ E₁ E₂ v ⊞₂ cone_convex_combination S n m ε γ' E₁ E₂ v := by
  rw [cone_convex_as_scaled S hε, cone_convex_as_scaled S hε, cone_convex_as_scaled S hε, truncated_scale_additive, truncated_scale_additive]
  exact cone_image_additivity S (truncated_scale_n_term hγ hm tsub_le_self) (truncated_scale_n_term hγ' hm tsub_le_self) (truncated_scale_n_term hγ hm hε)
    (truncated_scale_n_term hγ' hm hε) hE v

theorem inner_product_convex_combination {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1 - ε) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    fin_sum_inclusion (cone_convex_combination S n m ε γ E₁ E₂ v) (cone_convex_combination S n m ε γ' E₁ E₂ v) =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * inner_product_module_map_teichmuller p γ γ' := by
  have epsilon_minus_one_mem : ε ≤ 1 := hε.trans tsub_le_self
  rw [cone_convex_as_scaled S epsilon_minus_one_mem, cone_convex_as_scaled S epsilon_minus_one_mem,
    cross_entropy_additivity_same_point S (truncated_scale_n_term hγ hm tsub_le_self) (truncated_scale_n_term hγ' hm tsub_le_self) (truncated_scale_n_term hγ hm epsilon_minus_one_mem)
      (truncated_scale_n_term hγ' hm epsilon_minus_one_mem) (fun i μ _ => truncated_scale_monotone hε i μ) (fun i μ _ => truncated_scale_monotone hε i μ) hE v,
    inner_product_scaled_functions hγ hγ' hm, inner_product_scaled_functions hγ hγ' hm]
  ring

theorem distance_convex_combination {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n) {ε : ℝ≥0}
    (hε : ε ≤ 1) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (cone_convex_combination S n m ε γ E₁ E₂ v) (cone_convex_combination S n m ε γ' E₁ E₂ v) ^ 2 =
      (2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * l2_distance_squared p γ γ' := by
  rw [cone_convex_as_scaled S hε, cone_convex_as_scaled S hε,
    step_function_structure_matrix_step_filtration_foundations.distance_formula_cone_pair_construction_and_distance S (truncated_scale_n_term hγ hm tsub_le_self) (truncated_scale_n_term hγ hm hε)
      (truncated_scale_n_term hγ' hm tsub_le_self) (truncated_scale_n_term hγ' hm hε) hE v,
    norm_sq_scaled_functions hγ hγ' hm, norm_sq_scaled_functions hγ hγ' hm]
  ring

theorem distance_cone_step {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (cone_step_function S n m γ E₁ E₂ v) (cone_step_function S n m γ' E₁ E₂ v) ^ 2 = (2 * m + 1) * l2_distance_squared p γ γ' := by
  rw [cone_step_as_scaled, cone_step_as_scaled,
    step_function_structure_matrix_step_filtration_foundations.distance_formula_cone_pair_construction_and_distance S (truncated_scale_n_term hγ hm le_rfl) (truncated_scale_n_term hγ hm zero_le)
      (truncated_scale_n_term hγ' hm le_rfl) (truncated_scale_n_term hγ' hm zero_le) hE v,
    norm_sq_scaled_functions hγ hγ' hm, norm_sq_scaled_functions hγ hγ' hm]
  push_cast
  ring

theorem inner_product_sum_inequality {ι : Type} (t : Finset ι) {γ : ι → ℝ → ℝ≥0} (hγ : ∀ i ∈ t, cotype_condition p (γ i))
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (u : W.M.F) (v : OnePoint (ZMod p)) :
    ∑ i ∈ t, fin_sum_inclusion u (cone_convex_combination S n m ε (γ i) E₁ E₂ v) ≤ fin_sum_inclusion u (cone_convex_combination S n m ε (∑ i ∈ t, γ i) E₁ E₂ v) := by
  classical
  revert hγ
  refine Finset.induction_on t (fun _ => ?_) (fun a s ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, cone_convex_as_scaled S hε, truncated_scale_zero, truncated_scale_zero, bracket_zero S hE v,
      inner_zero_right_normed_cone_structure_3]
  · have hs : ∀ i ∈ s, cotype_condition p (γ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      cone_convex_additive S (h a (Finset.mem_insert_self a s)) (cotype_condition.height_sum_le_bounded_arithmetic_instances_3 hs) hm hε hE v]
    linarith [ih hs, additive_pairing u (cone_convex_combination S n m ε (γ a) E₁ E₂ v) (cone_convex_combination S n m ε (∑ i ∈ s, γ i) E₁ E₂ v)]

theorem inner_product_cone_step_nonneg {γ γ' : ℝ → ℝ≥0} (hγ : cotype_condition p γ) (hγ' : cotype_condition p γ') (hm : m < n)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (w v : OnePoint (ZMod p)) :
    0 ≤ fin_sum_inclusion (cone_step_function S n m γ E₁ E₂ w) (cone_step_function S n m γ' E₁ E₂ v) := by
  rw [cone_step_as_scaled, cone_step_as_scaled]
  have eval_sum_result : ∀ i, ∀ μ ∈ support_interval p, truncated_scale m 0 γ i μ ≤ truncated_scale m 1 γ i μ := fun i μ _ => truncated_scale_monotone zero_le i μ
  have h_witness_71 : ∀ i, ∀ μ ∈ support_interval p, truncated_scale m 0 γ' i μ ≤ truncated_scale m 1 γ' i μ := fun i μ _ => truncated_scale_monotone zero_le i μ
  by_cases hwv : w = v
  · subst hwv
    rw [cross_entropy_additivity_same_point S (truncated_scale_n_term hγ hm le_rfl) (truncated_scale_n_term hγ' hm le_rfl) (truncated_scale_n_term hγ hm zero_le)
      (truncated_scale_n_term hγ' hm zero_le) eval_sum_result h_witness_71 hE w, inner_product_scaled_functions hγ hγ' hm, inner_product_scaled_functions hγ hγ' hm]
    have := bilinear_form_nonneg_cone_evaluation_decomposition (p := p) γ γ'
    positivity
  · rw [cross_entropy_additivity_distinct_points S (truncated_scale_n_term hγ hm le_rfl) (truncated_scale_n_term hγ' hm le_rfl) (truncated_scale_n_term hγ hm zero_le)
      (truncated_scale_n_term hγ' hm zero_le) eval_sum_result h_witness_71 hE hwv, inner_product_scaled_functions hγ hγ' hm, inner_product_scaled_functions hγ hγ' hm]
    have := bilinear_form_nonneg_cone_evaluation_decomposition (p := p) γ γ'
    positivity

end additive_combinatorics_sieve.Cone
