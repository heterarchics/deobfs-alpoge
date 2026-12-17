module
public import Proofs.cone_sum_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.cone_measure_decomposition
public import Proofs.cone_measure_decomposition_2
public import Proofs.measurable_cone_partition
public import Proofs.cone_entropy_interpolation
public import Proofs.cone_variance_bound
public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_set_integrability
public import Proofs.p_adic_grid_measure
public import Proofs.modular_pair_constructions_2
public import Proofs.kernel_equivariance_local
public import Proofs.measurable_indicator_integrability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.approximation_error_and_energy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : product_finite_type → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : product_finite_type → ZMod (p ^ n)}

section section_name_10

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem function_vanishes_outside_support (hUI : ∀ i, U i ⊆ open_interval_one_to_p p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ open_interval_one_to_p p) :
    cone_weighted_sum_def U γ m μ = 0 := by
  simp [cone_weighted_sum_def, indicator_vanishes_outside_cone_integral_properties (hUI _) hμ]

theorem integrability_and_integral_formula_approximation_error_and_energy_bounds (hW : prime_interval_and_condition_prop) (h_chi_mul : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ open_interval_one_to_p p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (cone_weighted_sum_def U γ m μ : ℝ)) (inverse_measure_on_Ico p) ∧
      integral_single p (cone_weighted_sum_def U γ m) = ∑ i, (γ m i : ℝ) * integral_single p (combined_subspace (U i)) := by
  have he : (fun μ => (cone_weighted_sum_def U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (combined_subspace (U i) μ : ℝ) := by
    funext μ; simp [cone_weighted_sum_def]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (integrable_indicator_on_support hW (h_chi_mul i) (hUI i)).const_mul _
  · unfold integral_single
    rw [he, integral_finsetSum _ fun i _ => (integrable_indicator_on_support hW (h_chi_mul i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem double_sum_reindexing_approximation_error_and_energy_bounds (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem integral_decomposition_with_error (hW : prime_interval_and_condition_prop) (h_chi_mul : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ open_interval_one_to_p p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : decreasing_truncated_sequence_prop n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ open_interval_one_to_p p, cone_cumulative_sum_def n U γ φ m μ + e * cone_weighted_sum_def U γ m μ = C m μ) :
    top_val p n C = top_val p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * integral_single p (cone_weighted_sum_def U γ m) := by
  obtain ⟨h_max_ideal_prop, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (C j)) = integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), integral_single p (cone_weighted_sum_def U γ m) + e * integral_single p (cone_weighted_sum_def U γ j) := by
    intro j
    have hf : (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (C j) μ : ℝ)) = fun μ => ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (cone_weighted_sum_def U γ m μ : ℝ)) + e * (cone_weighted_sum_def U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ open_interval_one_to_p p
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [cone_cumulative_sum_def]
      · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, function_vanishes_outside_support hUI γ _ hμ]
    have hi1 := nonneg_bounded_implies_integrable (p := p) (h_max_ideal_prop j) (C := B) fun μ _ => hB j μ
    have norm_inv_two_i_complex_le_one : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (cone_weighted_sum_def U γ m μ : ℝ)) (inverse_measure_on_Ico p) :=
      integrable_finsetSum _ fun m _ => (integrability_and_integral_formula_approximation_error_and_energy_bounds hW h_chi_mul hUI γ m).1
    have h3 := (integrability_and_integral_formula_approximation_error_and_energy_bounds hW h_chi_mul hUI γ j).1.const_mul (e : ℝ)
    unfold integral_single
    rw [hf]
    calc ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (cone_weighted_sum_def U γ m μ : ℝ) +
            e * (cone_weighted_sum_def U γ j μ : ℝ)) ∂inverse_measure_on_Ico p
        = ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (cone_weighted_sum_def U γ m μ : ℝ)) ∂inverse_measure_on_Ico p +
            ∫ μ, e * (cone_weighted_sum_def U γ j μ : ℝ) ∂inverse_measure_on_Ico p := integral_add (hi1.add norm_inv_two_i_complex_le_one) h3
      _ = _ := by
        rw [integral_add hi1 norm_inv_two_i_complex_le_one, integral_finsetSum _ fun m _ => (integrability_and_integral_formula_approximation_error_and_energy_bounds hW h_chi_mul hUI γ m).1,
          integral_const_mul]
  unfold additive_combinatorics_sieve.Cone.top_val
  simp only [hj, Finset.sum_add_distrib, double_sum_reindexing_approximation_error_and_energy_bounds, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem integral_scaling_by_constant (hUI : ∀ i, U i ⊆ open_interval_one_to_p p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ open_interval_one_to_p p, c * cone_weighted_sum_def U γ m μ = g μ) :
    integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) = c * integral_single p (cone_weighted_sum_def U γ m) := by
  have hf : (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ)) = fun μ => (c : ℝ) * (cone_weighted_sum_def U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, function_vanishes_outside_support hUI γ _ hμ]
  unfold integral_single
  rw [hf, integral_const_mul]

theorem truncated_integral_bound_approximation_error_and_energy_bounds (hW : prime_interval_and_condition_prop) (h_chi_mul : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ open_interval_one_to_p p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ open_interval_one_to_p p, c * cone_weighted_sum_def U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (obtain_witness : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U i)) := by
  set w : ℝ → ℝ := fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have h_wm_formula : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator cone_set_is_measurable)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [hw, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((combined_subspace (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [hw]
      rw [show (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) = g μ by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [cone_weighted_sum_def, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, indicator_vanishes_outside_cone_integral_properties (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (combined_subspace (U i) μ : ℝ) * w μ) (inverse_measure_on_Ico p) := fun i =>
    bounded_measurable_implies_integrable_approximation_error_and_energy_bounds (p := p) ((measurable_coe_nnreal_real.comp (indicator_of_measurable_set_is_measurable (h_chi_mul i))).mul h_wm_formula) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (cone_measure_le_p hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold inner_product_module_map_teichmuller
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold integral_single
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrable_indicator_on_support hW (h_chi_mul i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have h_mu_plus_i_ne_zero := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [h_mu_plus_i_ne_zero.1]
    simp only [hw, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem h_mu_plus_i_ne_zero, combined_subspace, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((obtain_witness i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [combined_subspace, Set.indicator_of_notMem hμ]

end section_name_10

end additive_combinatorics_sieve.approximation_error_and_energy_bounds
