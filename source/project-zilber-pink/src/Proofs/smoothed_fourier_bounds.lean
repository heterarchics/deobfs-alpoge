module
public import Proofs.cone_mollifier_construction
public import Proofs.inverse_measure_finiteness

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space additive_combinatorics_sieve.Cone

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D)

theorem self_pair_inner_product_bound {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) ≤ B ^ 2 * Real.log p := by
  haveI := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have hle : ∀ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold inner_product_module_map_teichmuller
  calc ∫ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ) * (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ)) ∂inverse_measure_on_Ico p ≤ ∫ _μ, B ^ 2 ∂inverse_measure_on_Ico p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part, mul_comm]

theorem multi_self_pairing_bound {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    inner_product_of_Z_up p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold inner_product_of_Z_up
  calc ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => self_pair_inner_product_bound hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem smoothed_fourier_coefficient_bound {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : saturation_set → ZMod (p ^ n)} (hL : proper_analytic_action_data L) :
    p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← norm_sq_eq_sq_norm, cone_inner_product_formula automorphic_data_structure_automorphic_equivariance_bounds ha ha hL]
  calc inner_product_of_Z_up p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := multi_self_pairing_bound (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem smoothed_fourier_nonneg {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) {L : saturation_set → ZMod (p ^ n)} (hL : proper_analytic_action_data L) :
    stabilizer_of_coloring L (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L) := by
  refine stabilizer_of_coloring.mono (cone_level_compatibility automorphic_data_structure_automorphic_equivariance_bounds ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem convolution_smoothed_fourier_bound (hw : prime_interval_and_condition_prop) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (h_c_sq_bound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : saturation_set → ZMod (p ^ n)} (hL : proper_analytic_action_data (pair_height_add L L')) :
    p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hL
  have omega1_relation : 0 ≤ M := by linarith
  have h0 : fin_sum_inclusion (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L) (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n c L') = 0 :=
    inner_indep_families_zero hI ((cone_construction_is_cone automorphic_data_structure_automorphic_equivariance_bounds ha).valid_implies_well_formed L hL₁) (smoothed_fourier_nonneg automorphic_data_structure_automorphic_equivariance_bounds ha hL₁) (smoothed_fourier_nonneg automorphic_data_structure_automorphic_equivariance_bounds hc hL₂)
  have hx := smoothed_fourier_coefficient_bound automorphic_data_structure_automorphic_equivariance_bounds omega1_relation ha ha4 hL₁
  have hy := smoothed_fourier_coefficient_bound automorphic_data_structure_automorphic_equivariance_bounds omega1_relation hc h_c_sq_bound hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : p_adic_norm_formula (mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n a L ⊞₂ mollifier_function_construction automorphic_data_structure_automorphic_equivariance_bounds n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [norm_sq_expansion, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 h2

end additive_combinatorics_sieve
