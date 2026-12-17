module

public import Proofs.spectral_frame_parameters
public import Proofs.additive_combination_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.entropy_partition_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem entropy_bound_with_error_terms (w : main_construction_data_additive_combinatorics_sieve) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).step_mean = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.approximation_sequence (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A) :
    ∑ i ∈ s, field_element_sum ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * weighted_log_distance ν ≤ field_element_sum ν (span_of_finset_pairwise s p) := by
  classical
  obtain ⟨v, boolean_component_weight, hdist, degree_weighted_log_eq⟩ := rational_approximation_finset_field_galois_approximation w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.nonneg_D_when_N_zero boolean_component_weight.fin
  have h1 := degree_weighted_log_eq ν
  rw [map_decomposition_field_galois_approximation, Finset.sum_sub_distrib] at h1
  have height_one_spectrum_of_maximal := lipschitz_constant_nonneg ν
  have h2 := (abs_le.mp (lipschitz_bound_on_w_function ν v (span_of_finset_pairwise s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist height_one_spectrum_of_maximal
  have h_e_eq_zero : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg h_e_eq_zero height_one_spectrum_of_maximal
  nlinarith

end spectral_character_approximation.entropy_partition_approximation

end
