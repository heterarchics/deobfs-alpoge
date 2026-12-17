module
public import Proofs.cone_construction_properties
public import Proofs.inverse_measure_finiteness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (good_points_density : zeta_measure_structure D)

theorem self_pair_inner_product_bound {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) ≤ B ^ 2 * Real.log p := by
  haveI := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have hle : ∀ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold inner_product_module_map_teichmuller
  calc ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ)) ∂inverse_measure_on_Ico p ≤ ∫ _μ, B ^ 2 ∂inverse_measure_on_Ico p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part, mul_comm]

theorem multi_self_pairing_bound {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    cross_sum_p_adic p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold cross_sum_p_adic
  calc ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => self_pair_inner_product_bound hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem smoothed_fourier_coefficient_bound {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : product_finite_type → ZMod (p ^ n)} (hL : uniform_random_variable L) :
    norm_from_origin (mollifier_function_construction good_points_density n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← norm_sq_eq_sq_norm, cone_inner_product_formula good_points_density ha ha hL]
  calc cross_sum_p_adic p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := multi_self_pairing_bound (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem smoothed_fourier_nonneg {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {L : product_finite_type → ZMod (p ^ n)} (hL : uniform_random_variable L) :
    stabilizer_of_coloring L (mollifier_function_construction good_points_density n a L) := by
  refine stabilizer_of_coloring.mono (cone_level_compatibility good_points_density ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem convolution_smoothed_fourier_bound (hw : prime_interval_and_condition_prop) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (h_c_sq_bound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : product_finite_type → ZMod (p ^ n)} (hL : uniform_random_variable (shifted_pair L L')) :
    norm_from_origin (mollifier_function_construction good_points_density n a L ⊞₂ mollifier_function_construction good_points_density n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hL
  have omega1_relation : 0 ≤ M := by linarith
  have h0 : inner_product_form (mollifier_function_construction good_points_density n a L) (mollifier_function_construction good_points_density n c L') = 0 :=
    inner_indep_families_zero hI ((cone_construction_is_cone good_points_density ha).apply_satisfies L hL₁) (smoothed_fourier_nonneg good_points_density ha hL₁) (smoothed_fourier_nonneg good_points_density hc hL₂)
  have hx := smoothed_fourier_coefficient_bound good_points_density omega1_relation ha ha4 hL₁
  have hy := smoothed_fourier_coefficient_bound good_points_density omega1_relation hc h_c_sq_bound hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : norm_from_origin (mollifier_function_construction good_points_density n a L ⊞₂ mollifier_function_construction good_points_density n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [norm_sq_expansion, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h2

end additive_combinatorics_sieve
