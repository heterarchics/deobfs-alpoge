module

public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
import Proofs.cone_concentration_bound
import Proofs.cone_volume_truncation
import Proofs.cone_decomposition_equidistribution
import Proofs.binomial_triangular_matrix
import Proofs.cone_decomposition_validity
import Proofs.pair_cone_evaluation_properties
import Proofs.weighted_sum_step_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.normalization_structure.truncated_cone_transfer

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

private theorem truncated_cone_equals_full_cone {r m k n i₀ kl uniform_zero_bound : ℕ} {g : Parameters} {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ μ, weighted_sum_over_partition g f μ ≤ n)
    (h_pow_bound_20 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + uniform_zero_bound) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < weighted_sum_over_partition g f μ) :
    make_tuple r m k n g i₀ kl uniform_zero_bound i j μ = truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i j μ := by
  classical
  have hpos : weighted_sum_over_partition g f μ ≠ 0 := by omega
  obtain ⟨t, _, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.pairing_map t := by
    by_contra hc
    exact kernel_nonzero_2 (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact kernel_nonzero_2 (by simp [hc])
  obtain ⟨height_eq_one_when_in_ring, height_of_pair_u_one⟩ := h_pow_bound_20 t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (bilinear_form_neg_left μ))
  have hnt : pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, height_of_pair_u_one⟩)]
    · simp [if_pos height_eq_one_when_in_ring, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.pairing_map t' := fun hc => Set.disjoint_left.1 (Parameters.disjoint_intervals g ht') hc hμt
      simp [hno]
  simp only [make_tuple, truncation_cone_approximation.shifted_threshold_coefficient, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem truncated_cone_le_full_cone {r m k n i₀ kl uniform_zero_bound : ℕ} {g : Parameters} {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ μ, weighted_sum_over_partition g f μ ≤ n)
    (h_pow_bound_20 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + uniform_zero_bound) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i j μ ≤ make_tuple r m k n g i₀ kl uniform_zero_bound i j μ := by
  by_cases hij : (i : ℕ) + j < weighted_sum_over_partition g f μ
  · exact (truncated_cone_equals_full_cone bilinear_form_neg_left h_pow_bound_20 i j μ hij).ge
  · simp only [truncation_cone_approximation.shifted_threshold_coefficient, if_neg hij]
    positivity

private theorem cone_index_truncated_equals_full {p : ℕ} [Fact p.Prime] {r m k n i₀ kl uniform_zero_bound : ℕ} {g : Parameters} {f : ℕ → ℕ}
    (bilinear_form_neg_left : ∀ μ, weighted_sum_over_partition g f μ ≤ n) (h_pow_bound_20 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + uniform_zero_bound) (i : Fin (m + 1)) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (make_tuple r m k n g i₀ kl uniform_zero_bound i) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i) =
      additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i) := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < weighted_sum_over_partition g f μ
  · rw [show additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (make_tuple r m k n g i₀ kl uniform_zero_bound i j) μ = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i j) μ by
      unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps Set.indicator
      rw [truncated_cone_equals_full_cone bilinear_form_neg_left h_pow_bound_20 i j μ hij]]
  · have h0 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i j) μ = 0 := by
      simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply, truncation_cone_approximation.shifted_threshold_coefficient, hij]
    simp [h0]

theorem cone_volume_transfer_inequality {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {n : ℕ} {ϖ : ℝ≥0} {g : Parameters} {f : ℕ → ℕ} {r m k i₀ kl uniform_zero_bound : ℕ}
    (main_conjunction_third_group_holds : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : truncation_cone_approximation.bounded_support_function P n ϖ (weighted_sum_over_partition g f)) (h_pow_bound_20 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + uniform_zero_bound)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ (truncation_cone_approximation.weighted_average_moment_function (w.sys P h7) n ϖ m k (weighted_sum_over_partition g f))
      (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (make_tuple r m k n g i₀ kl uniform_zero_bound))) :
    approx_pair_shift_probabilistic_independence_bounds_2 (√(4 * δ * √(cone_pairing_sum P n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)))))
      (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f))) (truncation_cone_approximation.weighted_average_moment_function (w.sys P h7) n ϖ m k (weighted_sum_over_partition g f)) := by
  classical
  have hW : additive_combinatorics_sieve.prime_interval_and_condition_prop := w.rational_linear_map_integrality
  have hmn : m ≤ n := by omega
  have bilinear_form_neg_left : ∀ μ, weighted_sum_over_partition g f μ ≤ n := hB.le
  have ha : ∀ i, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) i) := truncation_cone_approximation.of_truncation_cone_approximation hB
  have hb : ∀ i, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (make_tuple r m k n g i₀ kl uniform_zero_bound i) := fun i => by
    have hsplit : make_tuple r m k n g i₀ kl uniform_zero_bound i = ((5 * r - k : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j n 1 +
        (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i) := by
      funext j μ
      simp only [make_tuple, Pi.add_apply, Pi.smul_apply, smul_eq_mul, additive_combinatorics_sieve.Cone.truncate_at_j]
      split_ifs <;> simp
    rw [hsplit]
    exact additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_property_additive (cone_construction_equidistribution.scalar_mul_preserves_bound (cone_construction_equidistribution.cone_unit_satisfies n) _)
      (cone_construction_equidistribution.scalar_mul_preserves_bound (cone_construction_equidistribution.cone_bound_from_g g hmn i₀ kl uniform_zero_bound _) _)
  have he : ∀ E : product_finite_type → Fin (m + 1) → ZMod ((P : ℕ) ^ n), uniform_random_variable E →
      inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (make_tuple r m k n g i₀ kl uniform_zero_bound) E)
                          (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) E) -
        inner_product_form (truncation_cone_approximation.weighted_average_moment_function (w.sys P h7) n ϖ m k (weighted_sum_over_partition g f) E)
          (additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) E) ≤ 0 := by
    intro E hE
    rw [additive_combinatorics_sieve.Cone.transform_inner_product_formula (w.sys P h7) hb ha hE]
    have h1 := truncation_cone_approximation.cone_volume_upper_bound (w.sys P h7) hW h7 hn hϖ hB main_conjunction_third_group_holds hE
    have h2 : cone_with_integer_shift (w.sys P h7) n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) E 0 =
        additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) E := by
      unfold cone_with_integer_shift
      congr 1
      funext ω
      simp [binomial_power_matrix, at_zero_is_one]
    rw [h2] at h1
    have h3 : ∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic P n (make_tuple r m k n g i₀ kl uniform_zero_bound α) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) α) =
        cone_pairing_sum P n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) := by
      unfold cone_pairing_sum
      exact Finset.sum_congr rfl fun α _ => cone_index_truncated_equals_full bilinear_form_neg_left h_pow_bound_20 α
    rw [h3]
    linarith
  have key := truncation_cone_approximation.cone_concentration_bound (w.sys P h7) hW ha hb (fun i j μ _ => truncated_cone_le_full_cone bilinear_form_neg_left h_pow_bound_20 i j μ)
    (truncation_cone_approximation.equivariance_of_truncation (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, additive_combinatorics_sieve.Cone.cross_sum_p_adic P n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) α)
      (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f) α)) = 4 * δ * √(cone_pairing_sum P n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f))) := by
    simp only [cone_pairing_sum, mul_zero, zero_add]
  rwa [hfin] at key

end spectral_character_approximation.normalization_structure.truncated_cone_transfer
