module
public import Proofs.cone_operation_properties
public import Proofs.event_probability_bounds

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

theorem spectrum_member_strict_bounds (hW : prime_interval_and_condition_prop) {μ : ℝ} (h : μ ∈ support_interval p) : 1 < μ ∧ μ < p := by
  rw [hW.1 p] at h
  exact h

theorem indicator_le_nnnorm_p (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hUI : U ⊆ support_interval p) (μ : ℝ) : indicator_nnreal_module_map_teichmuller U μ ≤ (p : ℝ≥0) := by
  unfold indicator_nnreal_module_map_teichmuller
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    have := (spectrum_member_strict_bounds hW (hUI hμ)).2
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [(spectrum_member_strict_bounds hW (hUI hμ)).1])]
    exact_mod_cast this.le
  · rw [Set.indicator_of_notMem hμ]
    exact zero_le

theorem measurable_step_function_step_function_approximation {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicator_nnreal_module_map_teichmuller U) :=
  measurable_real_toNNReal.indicator hU

private theorem bounded_measurable_function_property {n j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    decreasing_truncated_sequence_prop n (truncate_at_j j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold truncate_at_j; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold truncate_at_j; funext μ; simp [show ¬ m < j by omega]

theorem truncation_pair_property (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {n m : ℕ}
    (hm : m < n) (ε : ℝ≥0) (hε : ε ≤ 1) : decreasing_truncated_sequence_prop n (cone_split_complement U m ε) ∧ decreasing_truncated_sequence_prop n (cone_split_remainder U m ε) := by
  have hg := measurable_step_function_step_function_approximation hU
  have hb := indicator_le_nnnorm_p hW hUI
  constructor
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold cone_split_complement; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold cone_split_complement; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le tsub_le_self).trans (hb μ)
      · exact zero_le
    · unfold cone_split_complement; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le tsub_le_self
    · unfold cone_split_complement; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]
  · refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · unfold cone_split_remainder; split_ifs
      · exact hg
      · exact hg.const_smul _
      · exact measurable_const
    · unfold cone_split_remainder; split_ifs
      · exact hb μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact (mul_le_of_le_one_left zero_le hε).trans (hb μ)
      · exact zero_le
    · unfold cone_split_remainder; split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;> first | omega | exact le_rfl | exact zero_le |
        exact mul_le_of_le_one_left zero_le hε
    · unfold cone_split_remainder; funext μ; simp [show ¬ i < m by omega, show i ≠ m by omega]

theorem restriction_of_vanishing_function {γ : ℝ → ℝ≥0} (h : ∀ μ ∉ support_interval p, γ μ = 0) : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p γ = γ := by
  funext μ
  unfold additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  by_cases hμ : μ ∈ support_interval p
  · rw [Set.indicator_of_mem hμ]
  · rw [Set.indicator_of_notMem hμ, h μ hμ]

theorem indicator_zero_outside_partition {U : Set ℝ} {μ : ℝ} (h : μ ∉ U) : indicator_nnreal_module_map_teichmuller U μ = 0 := by
  unfold indicator_nnreal_module_map_teichmuller
  exact Set.indicator_of_notMem h _

theorem inner_form_scalar_mul (γ : ℝ → ℝ≥0) (c : ℝ≥0) : inner_product_module_map_teichmuller p (c • γ) (c • γ) = (c : ℝ) ^ 2 * inner_product_module_map_teichmuller p γ γ := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem inner_form_zero_zero : inner_product_module_map_teichmuller p 0 0 = 0 := by
  unfold inner_product_module_map_teichmuller
  simp

theorem piecewise_sum_formula_cone_evaluation_decomposition {n m : ℕ} (hm : m < n) (A B : ℝ) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + 1 + r := ⟨n - (m + 1), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range m, (if x < m then A else if x = m then B else 0) = m * A := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)]
    simp
  have h2 : ∑ x ∈ Finset.range r, (if m + 1 + x < m then A else if m + 1 + x = m then B else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (lt_irrefl m), if_pos rfl]
  ring

variable {U : Set ℝ} {m : ℕ} {ε : ℝ≥0}

theorem truncation_one_inner_form (hUI : U ⊆ support_interval p) (i : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_split_complement U m ε i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_split_complement U m ε i)) =
      (if i < m then 1 else if i = m then ((1 - ε : ℝ≥0) : ℝ) ^ 2 else 0) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have boolean_component_weight : ∀ μ ∉ support_interval p, cone_split_complement U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold cone_split_complement; split_ifs <;> simp [indicator_zero_outside_partition this]
  rw [restriction_of_vanishing_function boolean_component_weight]
  unfold cone_split_complement
  split_ifs
  · ring
  · rw [inner_form_scalar_mul]
  · rw [inner_form_zero_zero]; ring

theorem truncation_two_inner_form (hUI : U ⊆ support_interval p) (i : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_split_remainder U m ε i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_split_remainder U m ε i)) =
      (if i < m then 1 else if i = m then (ε : ℝ) ^ 2 else 0) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have boolean_component_weight : ∀ μ ∉ support_interval p, cone_split_remainder U m ε i μ = 0 := fun μ hμ => by
    have : μ ∉ U := fun h => hμ (hUI h)
    unfold cone_split_remainder; split_ifs <;> simp [indicator_zero_outside_partition this]
  rw [restriction_of_vanishing_function boolean_component_weight]
  unfold cone_split_remainder
  split_ifs
  · ring
  · rw [inner_form_scalar_mul]
  · rw [inner_form_zero_zero]; ring

theorem refined_approx_le_approx (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) : cone_split_remainder U m ε i μ ≤ cone_split_complement U m ε i μ := by
  unfold cone_split_remainder cone_split_complement
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_left hε _
  · exact le_rfl

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem cone_scaled_energy_identity (hW : prime_interval_and_condition_prop) (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n)
    (hε : ε ≤ 1 - ε) (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (k : ℝ≥0) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (k • cone_construction_cone_evaluation_decomposition_2 S n (cone_split_complement U m ε) (cone_split_remainder U m ε) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * ((2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) := by
  have epsilon_minus_one_mem : ε ≤ 1 := hε.trans tsub_le_self
  obtain ⟨hb, he⟩ := truncation_pair_property hW hU hUI hm ε epsilon_minus_one_mem
  have hle : ∀ i, ∀ μ ∈ support_interval p, cone_split_remainder U m ε i μ ≤ cone_split_complement U m ε i μ := fun i μ _ => refined_approx_le_approx hε i μ
  rw [norm_smul_nnreal, mul_pow, ← norm_sq_eq_sq_norm, cross_entropy_additivity_same_point S hb hb he he hle hle hE s]
  unfold inner_product_of_Z_up
  simp_rw [truncation_one_inner_form hUI, truncation_two_inner_form hUI]
  rw [← Finset.sum_mul, ← Finset.sum_mul, piecewise_sum_formula_cone_evaluation_decomposition hm, piecewise_sum_formula_cone_evaluation_decomposition hm]
  ring

theorem cone_sum_zero_function (N : Finset (OnePoint (ZMod p))) : limiting_density N (fun _ => 0) = 0 :=
  le_antisymm ((density_upper_bound_probabilistic_independence_bounds N _).trans (by simp)) zero_le

theorem midpoint_variance_identity (hW : prime_interval_and_condition_prop) (hUI : U ⊆ support_interval p) (hk : 3 ≤ N.card) (i : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (1 / 2) * (∑ _v ∈ N, ((truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ : ℝ) + (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (cone_scaled_sum N ((fun _ => truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) - fun _ => truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) i μ : ℝ) ^ 2 =
    (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
      (indicator_nnreal_module_map_teichmuller U μ : ℝ) ^ 2 := by
  have hμ1 := (spectrum_member_strict_bounds hW hμ).1
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold cone_scaled_sum truncate_at_j
  simp only [Pi.sub_apply]
  by_cases hU : μ ∈ U
  · have hg : indicator_nnreal_module_map_teichmuller U μ = μ.toNNReal := by unfold indicator_nnreal_module_map_teichmuller; exact Set.indicator_of_mem hU _
    have hpos : 0 < μ.toNNReal := Real.toNNReal_pos.mpr (by linarith)
    rcases lt_trichotomy i m with h | h |     h
    · rw [if_pos (by omega), if_pos h, if_pos h, tsub_self]
      simp only [zero_div, cone_sum_zero_function, mul_zero, NNReal.coe_zero]
      push_cast; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl i), if_neg (lt_irrefl i), if_pos rfl]
      simp only [Pi.zero_apply, tsub_zero,    NNReal.coe_zero, add_zero]
      rw [hg, div_self hpos.ne']
      have hds := (formula_large_card (N :=              N) (ω := 1) (by push_cast; linarith [show (3 : ℝ) ≤ N.card by exact_mod_cast hk]) le_rfl).1
      simp only [limit_delta_constant_weight] at hds
      push_cast at hds ⊢
      rw [hds]
      have : ((μ.toNNReal : ℝ)) = μ := Real.coe_toNNReal _ (by linarith)
      rw [this]
      ring
    · simp only [show ¬ i < m + 1 by omega,   show ¬ i < m by omega, show i ≠ m by omega, if_false]
      simp [cone_sum_zero_function]
  · have hg : indicator_nnreal_module_map_teichmuller U μ = 0 := indicator_zero_outside_partition hU
    split_ifs <;> simp [hg, cone_sum_zero_function]

private theorem p_is_measurable (hW : prime_interval_and_condition_prop) : MeasurableSet (support_interval p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem cone_sum_energy_upper_bound (hW : prime_interval_and_condition_prop) (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) s) ^ 2 ≤
      (m * (2 * (N.card : ℝ) ^ 2) + ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have hb : decreasing_truncated_sequence_prop n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) := bounded_measurable_function_property hm (measurable_step_function_step_function_approximation hU) (indicator_le_nnnorm_p hW hUI)
  have he : decreasing_truncated_sequence_prop n (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) := bounded_measurable_function_property hm.le (measurable_step_function_step_function_approximation hU) (indicator_le_nnnorm_p hW hUI)
  have hca : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ := by
    intro _ i μ _
    unfold truncate_at_j
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have key := cone_squared_norm_upper_bound S (N := N) (a := fun _ => truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (c := fun _ => truncate_at_j m (indicator_nnreal_module_map_teichmuller U))
    (fun _ => hb) (fun _ => he) hca hE (Z := fun _ : saturation_set => ()) (modular_update_probability.loc_implies_indep_trivial hE.1) (y := fun _ => 0)
    (fun _ _ => fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) s
  have complex_structure_sq := p_is_measurable (p := p) hW
  have hint : ∀ i, ∫ μ in support_interval p, ((1 / 2) * (∑ _v ∈ N, ((truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i μ : ℝ) + (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i μ : ℝ))) ^ 2 +
      (1 / 2) * (cone_scaled_sum N ((fun _ => truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) - fun _ => truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) i μ : ℝ) ^ 2) ∂inverse_measure_on_Ico p =
      (if i < m then 2 * (N.card : ℝ) ^ 2 else if i = m then ((N.card : ℝ) ^ 2 + ((N.card : ℝ) - 2) ^ 2) / 2 else 0) *
        inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
    intro i
    rw [setIntegral_congr_fun complex_structure_sq fun μ hμ => midpoint_variance_identity hW hUI hk i hμ, integral_const_mul]
    congr 1
    unfold inner_product_module_map_teichmuller
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => by
      rw [indicator_zero_outside_partition fun h => hμ (hUI h)]; simp]
    congr 1
    funext μ
    ring
  calc p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v) s) ^ 2
      = p_adic_norm_formula (fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ v ⊞₂
          (fun _ => (0 : W.M.F)) v) s) ^ 2 := by simp only [op_zero_right]
    _ ≤ _ := key
    _ = _ := by
      simp only [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function]
      rw [Finset.sum_congr rfl fun i _ => hint i, ← Finset.sum_mul, piecewise_sum_formula_cone_evaluation_decomposition hm]
      unfold p_adic_norm_formula
      simp

end additive_combinatorics_sieve.Cone
