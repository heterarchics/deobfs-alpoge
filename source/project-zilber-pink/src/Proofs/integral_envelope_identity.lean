module
public import Proofs.step_function_cone_integral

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

theorem integral_split_upper_lower (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, decreasing_truncated_sequence_prop n (a v))
    (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (hac : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_upper_bound N a c i)) (indicator_nnreal_module_map_teichmuller U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i)) (indicator_nnreal_module_map_teichmuller U) =
      ∑ v ∈ N, (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i)) (indicator_nnreal_module_map_teichmuller U) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) (indicator_nnreal_module_map_teichmuller U)) := by
  have hA := cone_upper_sum_in_cone hW ha hc hac (N := N)
  have hC := cone_lower_sum_in_cone hW ha hc hac (N := N)
  have hγ := indicator_is_integrable hU hUI
  have h_sum_elim_eq : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_upper_bound N a c i) + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i) =
      ∑ v ∈ N, (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v i) + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ support_interval p
    · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast cone_upper_lower_sum_identity ha hc hac i μ hμ
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
  rw [cone_dist_symm, cone_dist_symm (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_bound_cone_evaluation_decomposition_2 N a c i)), ← p_functional_additive_in_second_arg (eval_produces_unit (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (eval_produces_unit (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, h_sum_elim_eq,
    integral_finset_sum_integral_envelope_and_step_function_decomposition hγ _ (fun v => (eval_produces_unit ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (eval_produces_unit ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [p_functional_additive_in_second_arg (eval_produces_unit ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (eval_produces_unit ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, cone_dist_symm, cone_dist_symm (indicator_nnreal_module_map_teichmuller U)]

theorem integral_congr_on_support {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    inner_product_module_map_teichmuller p f (indicator_nnreal_module_map_teichmuller U) = inner_product_module_map_teichmuller p f' (indicator_nnreal_module_map_teichmuller U) := by
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : indicator_nnreal_module_map_teichmuller U μ = 0 := by
        simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : indicator_nnreal_module_map_teichmuller U μ = 0 := by simp [indicator_nnreal_module_map_teichmuller, hμ]
    simp [h0]

theorem integral_add_indicator {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) (t : ℝ≥0) :
    inner_product_module_map_teichmuller p (f + t • indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) = inner_product_module_map_teichmuller p f (indicator_nnreal_module_map_teichmuller U) + t * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  have hγ : measurable_bdd_above_on_Ico p (indicator_nnreal_module_map_teichmuller U) := measurable_bdd_above_on_Ico.identity_is_polynomial_growth.pred_dom_indicator hU
  rw [cone_dist_symm, p_functional_additive_in_second_arg hf (hγ.smul t) hγ, cone_dist_symm (indicator_nnreal_module_map_teichmuller U) f]
  congr 1
  unfold inner_product_module_map_teichmuller
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem integral_sum_finite {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, measurable_bdd_above_on_Ico p (f v)) (s : Finset ι) :
    measurable_bdd_above_on_Ico p (∑ v ∈ s, f v) ∧ inner_product_module_map_teichmuller p (∑ v ∈ s, f v) (indicator_nnreal_module_map_teichmuller U) = ∑ v ∈ s, inner_product_module_map_teichmuller p (f v) (indicator_nnreal_module_map_teichmuller U) := by
  classical
  have hγ : measurable_bdd_above_on_Ico p (indicator_nnreal_module_map_teichmuller U) := measurable_bdd_above_on_Ico.identity_is_polynomial_growth.pred_dom_indicator hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact measurable_bdd_above_on_Ico.const (p := p) 0, ?_⟩
    simp [inner_product_module_map_teichmuller]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [cone_dist_symm, p_functional_additive_in_second_arg (hf j) ih.1 hγ, cone_dist_symm, cone_dist_symm (indicator_nnreal_module_map_teichmuller U), ih.2]

theorem integral_envelope_identity {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, decreasing_truncated_sequence_prop n (a v))
    (hc : ∀ v, decreasing_truncated_sequence_prop n (c v)) (hac : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < cone_defect_term N (a - c) m μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_upper_bound N a c m)) (indicator_nnreal_module_map_teichmuller U) + ∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v m)) (indicator_nnreal_module_map_teichmuller U) +
                                         2 * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_bound_cone_evaluation_decomposition_2 N a c m)) (indicator_nnreal_module_map_teichmuller U) + ∑ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) (indicator_nnreal_module_map_teichmuller U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with sym_implies
  have complex_structure_sq : MeasurableSet (support_interval p) := interval_measurable
  have hcp : ∀ v, measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact measurable_bdd_above_on_Ico.pred_dom_indicator ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ complex_structure_sq
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : indicator_nnreal_module_map_teichmuller U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [indicator_nnreal_module_map_teichmuller, hμ]
    simp [hz, inner_product_module_map_teichmuller]
  obtain ⟨μ₀, h_mu_exists, hμ₀⟩ := h0
  have block_sign_matrix : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v boolean_component_weight
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v boolean_component_weight μ hμ] at h
    rw [← h, add_comm]
  have sieve_nonzero_cond : ∀ μ ∈ U, 0 < μ →
      ((cone_defect_term N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have boolean_component_weight : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v boolean_component_weight
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v boolean_component_weight μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl boolean_component_weight, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, sym_implies, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold cone_defect_term at hg' ⊢
    rw [hX] at hg' ⊢
    have h_pos_x : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ h_pos_x.le, pos_of_mul_pos_right h_pos_x hpos.le⟩
  have hpos := (sieve_nonzero_cond μ₀ h_mu_exists hμ₀).2
  have h_sum_le_sum : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have h_theta_le_omega : (Θ : ℝ) ≤ Ω := by exact_mod_cast h_sum_le_sum
  have h_defect_lower_bound : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have mf_height_exponent_bound : Θ ≤ Ω + 1 := h_sum_le_sum.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v boolean_component_weight => by rw [block_sign_matrix μ hμ hp v boolean_component_weight]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, sym_implies,
      NNReal.coe_sum]
    ring
  have submatrix_from_rows : ∀ μ ∈ U, 0 < μ → additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_upper_bound N a c m) μ =
      (∑ v ∈ N, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) μ + ((Θ - 1) • indicator_nnreal_module_map_teichmuller U) μ := by
    intro μ hμ hp
    have hui_applied := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, cone_upper_bound, Set.indicator_of_mem hui_applied, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (sieve_nonzero_cond μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_defect_lower_bound, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_lower_bound_cone_evaluation_decomposition_2 N a c m) μ =
      (∑ v ∈ N, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) μ + ((Ω + 1 - Θ) • indicator_nnreal_module_map_teichmuller U) μ := by
    intro μ hμ hp
    have hui_applied := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, cone_lower_bound_cone_evaluation_decomposition_2, Set.indicator_of_mem hui_applied, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
    have h_bound_instance : cone_defect_term N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (sieve_nonzero_cond μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub h_bound_instance, hS μ hμ hp, (sieve_nonzero_cond μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub mf_height_exponent_bound, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a v m)) (indicator_nnreal_module_map_teichmuller U) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) (indicator_nnreal_module_map_teichmuller U) + ω v * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) := by
    intro v boolean_component_weight
    rw [← integral_add_indicator hU (hcp v) (ω v)]
    refine integral_congr_on_support fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem (hUI hμ), indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
    exact block_sign_matrix μ hμ hp v boolean_component_weight
  have hsum := integral_sum_finite (U := U) hU hcp N
  rw [integral_congr_on_support (f' := (∑ v ∈ N, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) + (Θ - 1) • indicator_nnreal_module_map_teichmuller U) submatrix_from_rows,
    integral_congr_on_support (f' := (∑ v ∈ N, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c v m)) + (Ω + 1 - Θ) • indicator_nnreal_module_map_teichmuller U) hCe, integral_add_indicator hU hsum.1, integral_add_indicator hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub h_defect_lower_bound,
    NNReal.coe_sub mf_height_exponent_bound, NNReal.coe_add, hΘ, sym_implies, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end additive_combinatorics_sieve.integral_envelope_and_step_function_decomposition
