module
public import Proofs.cone_partition_integral
public import Proofs.p_adic_grid_measure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem integral_bound_with_cone_error (hW : prime_interval_and_condition_prop) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ open_interval_one_to_p p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (h_delta_prime_bound : 0 ≤ δ') {U : ι → Set ℝ} (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) ≤
      ∑ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (combined_subspace (U i)) +
        δ' * (B * p * (inverse_measure_on_Ico p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (inverse_measure_on_Ico p) := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite
  obtain ⟨h_chi_mul, pairwise_disjoint_x, hUc, -, h_span_eq⟩ := hU
  have complex_structure_sq : open_interval_one_to_p p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_support_measurable : MeasurableSet (open_interval_one_to_p p) := by rw [complex_structure_sq]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ open_interval_one_to_p p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure, hBA⟩ := hA.2.1
  have h_k_g_snd : ∀ (γ : ℝ → ℝ≥0) μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p γ μ ≤ γ μ := by
    intro γ μ
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    by_cases h : μ ∈ open_interval_one_to_p p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have h_length_bound : ∀ i μ, (combined_subspace (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold combined_subspace
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [complex_structure_sq] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have entropy_bound_m : Measurable fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) := (hg.indicator h_support_measurable).coe_nnreal_real
  have h_measurable_27 : Measurable fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_support_measurable).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (combined_subspace (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_chi_mul i)).coe_nnreal_real
  have iL : Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m) μ : ℝ)) (inverse_measure_on_Ico p) := by
    refine (integrable_const ((B : ℝ) * integral_element_in_integral_closure_valuation_integral_closure)).mono' (entropy_bound_m.mul h_measurable_27).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) ≤ B := by exact_mod_cast (h_k_g_snd g μ).trans (hB μ)
    have h2 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m) μ : ℝ) ≤ integral_element_in_integral_closure_valuation_integral_closure := by
      exact_mod_cast (h_k_g_snd _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (combined_subspace (U i) μ : ℝ)) (inverse_measure_on_Ico p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (entropy_bound_m.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) ≤ B := by exact_mod_cast (h_k_g_snd g μ).trans (hB μ)
    exact mul_le_mul h1 (h_length_bound i μ) (by positivity) (by positivity)
  have key : ∀ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m) μ : ℝ) ≤
      ∑ i, (infimum_ratio_def n U A C m i : ℝ) * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (combined_subspace (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [complex_structure_sq] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (infimum_ratio_def n U A C m j : ℝ) * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (combined_subspace (U j) μ : ℝ)) =
          (infimum_ratio_def n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, combined_subspace, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (pairwise_disjoint_x hj) h hi
          simp only [combined_subspace, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (infimum_ratio_def n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [infimum_ratio_def, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [complex_structure_sq] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have hac_first_component := (hAC m x hxI).1
        have ho := h_span_eq (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [cone_indicator_function, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub hac_first_component, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((infimum_ratio_def n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp h_delta_prime_bound
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((infimum_ratio_def n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (infimum_ratio_def n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (infimum_ratio_def n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ = 0 := by simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg h_delta_prime_bound (by positivity)
  have algebra_map_to_quotient : Integrable (fun μ => ∑ i, (infimum_ratio_def n U A C m i : ℝ) *
      ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (combined_subspace (U i) μ : ℝ))) (inverse_measure_on_Ico p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold inner_product_module_map_teichmuller
  calc ∫ μ, (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m) μ : ℝ) ∂inverse_measure_on_Ico p
      ≤ ∫ μ, (∑ i, (infimum_ratio_def n U A C m i : ℝ) * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (combined_subspace (U i) μ : ℝ)) +
          δ' * (B * p)) ∂inverse_measure_on_Ico p := integral_mono iL (algebra_map_to_quotient.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add algebra_map_to_quotient (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
