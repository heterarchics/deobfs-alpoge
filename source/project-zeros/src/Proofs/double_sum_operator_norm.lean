module

public import Proofs.gauss_sum_moment_function
public import Proofs.probabilistic_independence_bounds_5
import Proofs.cone_approximation_bounds_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_cone_approximation.double_sum_integrability_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem double_sum_reindexing_identity_double_sum_integrability_identities (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem double_sum_linear_identity (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [double_sum_reindexing_identity_double_sum_integrability_identities r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem bounded_function_integrable {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (inverse_measure_on_Ico p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem support_preservation_under_vanishing {g : ℝ → ℝ≥0} (hf : bounded_support_function p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g = g := by
  funext μ
  unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
  by_cases h : μ ∈ open_interval_one_to_p p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.support_outside_range μ fun hμ => h (hf.h_support_subset_4 hμ)
    simp [Set.indicator, h, hg μ h0]

theorem exact_formula (hf : bounded_support_function p n ϖ f) : cone_self_pairing_sum p n (taylor_coefficient_matrix r f) = 5 * r * (r + 1) * additive_combinatorics_sieve.Cone.top_val p n (of_submodule f) := by
  classical
  have h_applied_8 : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (taylor_coefficient_matrix r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have subgroup_index_finite : ∀ j : ℕ, Measurable (of_submodule f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have h_case : ∀ (i : Fin (r + 1)) (j : ℕ), additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (taylor_coefficient_matrix r f i j) = taylor_coefficient_matrix r f i j := fun i j =>
    support_preservation_under_vanishing hf fun μ h0 => by simp [taylor_coefficient_matrix, h0]
  have power_series_homogenized_eval : ∀ j : ℕ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (of_submodule f j) = of_submodule f j := fun j =>
    support_preservation_under_vanishing hf fun μ h0 => by simp [of_submodule, h0]
  have h_subset : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (taylor_coefficient_matrix r f i j μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => bounded_function_integrable (h_applied_8 i j) (6 * r) fun μ => by
      unfold taylor_coefficient_matrix
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have h_context_2 : ∀ j : ℕ, Integrable (fun μ => (of_submodule f j μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun j => bounded_function_integrable (subgroup_index_finite j) 1 fun μ => by unfold of_submodule; split_ifs <;> simp
  have hL : cone_self_pairing_sum p n (taylor_coefficient_matrix r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (taylor_coefficient_matrix r f i j μ : ℝ) ∂inverse_measure_on_Ico p := by
    simp only [cone_self_pairing_sum, additive_combinatorics_sieve.Cone.top_val, h_case]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h_subset i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h_subset i j]
    rfl
  have hR : additive_combinatorics_sieve.Cone.top_val p n (of_submodule f) =
      ∫ μ, ∑ j ∈ Finset.range n, (of_submodule f j μ : ℝ) ∂inverse_measure_on_Ico p := by
    simp only [additive_combinatorics_sieve.Cone.top_val, power_series_homogenized_eval]
    rw [integral_finsetSum _ fun j _ => h_context_2 j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have height_bound_bilinear : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (taylor_coefficient_matrix r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (taylor_coefficient_matrix r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [taylor_coefficient_matrix, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [taylor_coefficient_matrix, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (of_submodule f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (of_submodule f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [of_submodule, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [of_submodule, Finset.mem_range.mp hj] : (of_submodule f j μ : ℝ) = 1)]
    simp
  simp only [height_bound_bilinear, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    double_sum_linear_identity r (f μ)]
  push_cast
  ring

end spectral_character_approximation.truncation_cone_approximation.double_sum_integrability_identities
