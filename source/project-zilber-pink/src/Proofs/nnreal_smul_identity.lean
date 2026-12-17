module
public import Proofs.diophantine_approximation_majorant
public import Proofs.dense_invariance_transform

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem main_construction_data_additive_combinatorics_sieve.nnreal_smul_scaling_identity (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico (P : ℕ) γ) (h_continuous_2 : measurable_bdd_above_on_Ico (P : ℕ) (predicate_monotone_in_radius_v2 (P : ℕ) γ)) {e : saturation_set → ZMod (P : ℕ)} (he : proper_analytic_action_data e) :
    l.toNNReal • w.convolution_decomposition_under_partition P (fun μ => predicate_monotone_in_radius_v2 (P : ℕ) γ μ / l.toNNReal) e = w.digits_to_matrix_element P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : predicate_monotone_in_radius_v2 (P : ℕ) (fun μ => predicate_monotone_in_radius_v2 (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • predicate_monotone_in_radius_v2 (P : ℕ) γ := by
    funext μ
    unfold predicate_monotone_in_radius_v2
    by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold main_construction_data_additive_combinatorics_sieve.convolution_decomposition_under_partition main_construction_data_additive_combinatorics_sieve.digits_to_matrix_element
  rw [hcc, (w.digits P).smul h_continuous_2 he, (w.core P).nnonneg_smul, smul_smul, mul_inv_cancel₀ hl', one_smul,
    dense_data_structure.dense_invariance_under_transform (w.digits P) (by omega) complex_structure_sq hγ h_continuous_2 he]

end additive_combinatorics_sieve
