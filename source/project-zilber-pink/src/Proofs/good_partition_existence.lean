module
public import Proofs.cone_partition_bounds_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι]

def good_partition_def (p : ℕ) (δ : ℝ) {κ : Type} (f : κ → ℝ → ℝ) (U : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = support_interval p ∧
    (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
    ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ

theorem existence_of_good_partition (hW : prime_interval_and_condition_prop) {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), good_partition_def p δ f U := by
  have h0 : decreasing_truncated_sequence_prop 0 (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  obtain ⟨ι, hι, U, -, -, h_chi_mul_2, pairwise_disjoint_x, hUc, hlo, -, -, -, -, -, h_span_eq_2⟩ :=
    cone_partition_approximation (p := p) hW (n := 0) (a := fun _ => 0) (c := fun _ => 0) (fun _ => h0) (fun _ => h0)
      (fun _ _ _ _ => ⟨le_rfl, le_rfl⟩) hδ f hf
  exact ⟨ι, hι, U, h_chi_mul_2, pairwise_disjoint_x, hUc, hlo, h_span_eq_2⟩

def infimum_ratio_def (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  if m < n then ⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal else 0

def corrected_coefficient_def (n : ℕ) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => C j μ - ∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
