module
public import Proofs.cone_variance_bounds
public import Proofs.cone_entropy_evaluation
public import Proofs.cone_relation_decomposition
public import Proofs.teichmuller_cone_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.measurable_weighted_measure_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : saturation_set → ZMod (p ^ n)}

theorem measurable_of_measurable_set {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicator_nnreal_module_map_teichmuller U) :=
  measurable_real_toNNReal.indicator hU

theorem bounded_by_hi_toNNReal {U : Set ℝ} {lo hi : ℝ} (h_ideal_factor : U ⊆ Set.Icc lo hi) (μ : ℝ) : indicator_nnreal_module_map_teichmuller U μ ≤ hi.toNNReal := by
  unfold indicator_nnreal_module_map_teichmuller
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (h_ideal_factor h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem summable_weighted_measure {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (h_ideal_factor : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ i, f (i + 1) ≤ f i) (rational_in_zmultiples_implies_zero : ∀ i, n ≤ i → f i = 0) :
    decreasing_truncated_sequence_prop n fun i => f i • indicator_nnreal_module_map_teichmuller U := by
  refine ⟨fun i => (measurable_of_measurable_set hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * indicator_nnreal_module_map_teichmuller U μ ≤ 1 * indicator_nnreal_module_map_teichmuller U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact bounded_by_hi_toNNReal h_ideal_factor μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (bilinear_form_add_left_pointwise_product_bilinear_shift i) (by positivity)
  · funext μ
    simp [rational_in_zmultiples_implies_zero i hi']

theorem piecewise_sum_formula_cone_evaluation_decomposition {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem cone_dist_symm [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p γ γ' = inner_product_module_map_teichmuller p γ' γ := by
  unfold inner_product_module_map_teichmuller
  simp only [mul_comm]

theorem sieve_construction_is_valid {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  by_cases h : μ ∈ support_interval p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem linear_in_first {x y z : ℕ → ℝ → ℝ≥0} (hx : decreasing_truncated_sequence_prop n x) (hy : decreasing_truncated_sequence_prop n y) (hz : decreasing_truncated_sequence_prop n z)
    (θ : ℝ≥0) : inner_product_of_Z_up p n (θ • x + y) z = θ * inner_product_of_Z_up p n x z + inner_product_of_Z_up p n y z := by
  unfold inner_product_of_Z_up
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((θ • x + y) i) = θ • additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (x i) + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (y i) := by
    unfold additive_combinatorics_sieve.predicate_monotone_in_radius_v2
    funext μ
    by_cases h : μ ∈ support_interval p <;> simp [h]
  have h_val_ge_one_2 : measurable_bdd_above_on_Ico p (θ • additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (x i)) := by
    obtain ⟨h1, B, hB⟩ := sieve_construction_is_valid (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, cone_dist_symm, p_functional_additive_in_second_arg h_val_ge_one_2 (sieve_construction_is_valid hy i) (sieve_construction_is_valid hz i), cone_dist_symm,
    cone_dist_symm (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (z i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (y i))]
  congr 1
  unfold inner_product_module_map_teichmuller
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end additive_combinatorics_sieve.measurable_weighted_measure_properties
