module
public import Proofs.bilinear_quadratic_identities
public import Proofs.cone_upper_lower_sums
public import Proofs.pointwise_limit_ordering_2
public import Proofs.group_action_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.integral_envelope_and_step_function_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem smul_step_function_evaluation (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • truncate_at_j j (indicator_nnreal_module_map_teichmuller U)) i μ = if i < j then t * indicator_nnreal_module_map_teichmuller U μ else 0 := by
  unfold truncate_at_j
  by_cases h : i < j <;> simp [h]

theorem smul_step_function_measurable {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • truncate_at_j j (indicator_nnreal_module_map_teichmuller U)) i) := by
  have hg : Measurable (indicator_nnreal_module_map_teichmuller U) := measurable_real_toNNReal.indicator hU
  unfold truncate_at_j
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem subtraction_preserves_property {a f : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hf : ∀ i, Measurable (f i))
    (h_frobenius_defect_eq : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : decreasing_truncated_sequence_prop n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, h_frobenius_defect_eq, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem cone_subtraction_decomposition {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ support_interval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    decreasing_truncated_sequence_prop n (a - min ω 1 • truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) ∧ decreasing_truncated_sequence_prop n (c - min ω 1 • truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) ∧
      (∀ i, ∀ μ ∈ support_interval p, (c - min ω 1 • truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) i μ ≤ (a - min ω 1 • truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) i μ) ∧
      min ω 1 • truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) + (a - min ω 1 • truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) = a ∧
      min ω 1 • truncate_at_j m (indicator_nnreal_module_map_teichmuller U) + (c - min ω 1 • truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) = c := by
  set θ := min ω 1 with hθ
  have theta_le_omega : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have h_length_bound_2 : ∀ μ, μ ∉ U → indicator_nnreal_module_map_teichmuller U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * indicator_nnreal_module_map_teichmuller U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * indicator_nnreal_module_map_teichmuller U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right theta_le_omega zero_le
    calc c m μ + θ * indicator_nnreal_module_map_teichmuller U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have zero_lin_term_eq_one : ∀ i, ∀ μ ∈ U, i ≤ m → θ * indicator_nnreal_module_map_teichmuller U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have h_continuous_theta : ∀ i, ∀ μ ∈ U, i < m → θ * indicator_nnreal_module_map_teichmuller U μ ≤ c i μ := fun i μ hμ hi =>
    (zero_lin_term_eq_one (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine subtraction_preserves_property ha (fun i => smul_step_function_measurable hU _ _ i)
      (fun i μ => ?_)
    rw [smul_step_function_evaluation, smul_step_function_evaluation]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [h_length_bound_2 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine subtraction_preserves_property hc (fun i => smul_step_function_measurable hU _ _ i)
      (fun i μ => ?_)
    rw [smul_step_function_evaluation, smul_step_function_evaluation]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [h_length_bound_2 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ complex_structure_sq
    simp only [Pi.sub_apply]
    rw [smul_step_function_evaluation, smul_step_function_evaluation]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ complex_structure_sq).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ complex_structure_sq).1
    · rw [h_length_bound_2 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ complex_structure_sq).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [smul_step_function_evaluation]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact zero_lin_term_eq_one i μ hμ (by omega)
      · rw [h_length_bound_2 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [smul_step_function_evaluation]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_continuous_theta i μ hμ hi
      · rw [h_length_bound_2 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem interval_measurable : MeasurableSet (support_interval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1

theorem cone_dist_symm (f g : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p f g = inner_product_module_map_teichmuller p g f := by
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  ring

theorem cone_integral_scalar_right (f g : ℝ → ℝ≥0) (t : ℝ≥0) : inner_product_module_map_teichmuller p f (t • g) = t * inner_product_module_map_teichmuller p f g := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem eval_produces_unit {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator interval_measurable, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ support_interval p
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, hB μ]
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]

theorem indicator_is_integrable {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) : measurable_bdd_above_on_Ico p (indicator_nnreal_module_map_teichmuller U) := by
  obtain ⟨hm, hb⟩ := cone_coefficient_and_variance_identities.indicator_measurable_and_bounded hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem finset_sum_integrable {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, measurable_bdd_above_on_Ico p (f i)) :
    measurable_bdd_above_on_Ico p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact measurable_bdd_above_on_Ico.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem integral_finset_sum_integral_envelope_and_step_function_decomposition {ι : Type} {δ : ℝ → ℝ≥0} (hδ : measurable_bdd_above_on_Ico p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, measurable_bdd_above_on_Ico p (f i)) : inner_product_module_map_teichmuller p δ (∑ i ∈ s, f i) = ∑ i ∈ s, inner_product_module_map_teichmuller p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inner_product_module_map_teichmuller]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, p_functional_additive_in_second_arg (hf j) (finset_sum_integrable s hf) hδ, ih]

theorem scaled_indicator_admissible_integral_envelope_and_step_function_decomposition {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : decreasing_truncated_sequence_prop n (t • truncate_at_j j (indicator_nnreal_module_map_teichmuller U)) := by
  refine cone_coefficient_and_variance_identities.summable_weighted_measure hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold truncate_at_j
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem pairing_step_function_decomposition {U : Set ℝ} (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • indicator_nnreal_module_map_teichmuller U) :
    inner_product_of_Z_up p n f g = ∑ i ∈ Finset.range m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f i)) (indicator_nnreal_module_map_teichmuller U) + x₁ * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f m)) (indicator_nnreal_module_map_teichmuller U) := by
  unfold inner_product_of_Z_up
  have hP : ∀ i, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f i)) (indicator_nnreal_module_map_teichmuller U) := by
    intro i
    rw [hg i, cone_coefficient_and_variance_identities.closure_scalar_mul, cone_coefficient_and_variance_identities.closure_of_indicator hUI, cone_integral_scalar_right]
  have hsplit : ∀ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (g i)) =
      (if i < m then inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f i)) (indicator_nnreal_module_map_teichmuller U) else 0) +
        (if i = m then x₁ * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f i)) (indicator_nnreal_module_map_teichmuller U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem integral_decomposition_indicator_plus_remainder {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • indicator_nnreal_module_map_teichmuller U + f') :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (indicator_nnreal_module_map_teichmuller U) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f') (indicator_nnreal_module_map_teichmuller U) + t * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have hc : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f = t • indicator_nnreal_module_map_teichmuller U + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ support_interval p
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, indicator_nnreal_module_map_teichmuller, hμU]
  have hγ := indicator_is_integrable hU hUI
  have hγ' : measurable_bdd_above_on_Ico p (t • indicator_nnreal_module_map_teichmuller U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, cone_dist_symm, p_functional_additive_in_second_arg hγ' (eval_produces_unit hf' hb) hγ, cone_integral_scalar_right, cone_dist_symm (indicator_nnreal_module_map_teichmuller U) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f')]
  ring

theorem admissible_sequence_yields_valid_element {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E) :
    stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  have hr : truncated_composition_in_kernel p n ∘ E = E := by
    funext ω
    simp [truncated_composition_in_kernel]
  rwa [hr] at h

theorem bilinear_construction_validity {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (v : OnePoint (ZMod p)) : is_nonpositive_on_special_set (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) ∧ stabilizer_of_coloring (pair_height_add E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  refine ⟨product_mmf_pairing.sum_of_eqv_elements_is_eqv (cone_construction_is_cone S ha) (cone_construction_is_cone S hc) hl,
    weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds ((admissible_sequence_yields_valid_element S ha hl.prod_fst_x).mono ?_) ((admissible_sequence_yields_valid_element S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [pair_height_add, Prod.mk.injEq] at h
    cases v with
    | infty => simp [one_point_linear_combo, h.2]
    | coe s => simp [one_point_linear_combo, h.1, h.2]
  · intro ω ω' h
    simp only [pair_height_add, Prod.mk.injEq] at h
    cases v with
    | infty => simp [one_point_swap_combo, h.1]
    | coe s => simp [one_point_swap_combo, h.2]

theorem bilinear_construction_smul {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (t : ℝ≥0)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n (t • a) (t • c) E₁ E₂ v = t • cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := single_update_comb_eq (p := p) hE v
  unfold cone_construction_cone_evaluation_decomposition_2 scaled_ker_projection
  rw [cone_construction_smul S ha t hL.prod_fst_x, cone_construction_smul S hc t hL.snd, normed_smul_metric_space.box_equivariant]

end additive_combinatorics_sieve.integral_envelope_and_step_function_decomposition
