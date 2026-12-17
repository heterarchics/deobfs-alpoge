module
public import Proofs.digit_approximation
public import Proofs.dense_set_transform_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem main_construction_data_additive_combinatorics_sieve.nnreal_smul_scaling_identity (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {l : ℝ} (hl : 0 < l) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_on_Ico (P : ℕ) γ) (h_continuous_2 : measurable_bdd_above_on_Ico (P : ℕ) (step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) γ)) {e : product_finite_type → ZMod (P : ℕ)} (he : uniform_random_variable e) :
    l.toNNReal • w.filter_set_def P (fun μ => step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) γ μ / l.toNNReal) e = w.digits_to_matrix_element P γ e := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hl' : l.toNNReal ≠ 0 := by simpa using hl
  have hcc : step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) (fun μ => step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) γ μ / l.toNNReal) = (l.toNNReal)⁻¹ • step_indicator_diff_orthogonal_pair_lattice_steps (P : ℕ) γ := by
    funext μ
    unfold step_indicator_diff_orthogonal_pair_lattice_steps
    by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ)
    · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
    · simp only [Set.indicator_of_notMem h, Pi.smul_apply, smul_eq_mul, mul_zero]
  unfold main_construction_data_additive_combinatorics_sieve.filter_set_def main_construction_data_additive_combinatorics_sieve.digits_to_matrix_element
  rw [hcc, (w.digits P).smul h_continuous_2 he, (w.core P).nnonneg_smul, smul_smul, mul_inv_cancel₀ hl', one_smul,
    dense_data_structure.filter_bound_with_measure (w.digits P) (by omega) complex_structure_sq hγ h_continuous_2 he]

end additive_combinatorics_sieve
