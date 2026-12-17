module

public import Proofs.symmetric_two_point_measure

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution

def ultraproduct_transfer_framework (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem ultraproduct_transfer_framework.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : ultraproduct_transfer_framework ν g m) (le : g' ≤ g) : ultraproduct_transfer_framework ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem convolution_measure_of_interval (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem ultraproduct_transfer_framework.convolve_probability_measure_preserves_property {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : ultraproduct_transfer_framework ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : ultraproduct_transfer_framework (μ ∗ ν) g m := fun a => by
  rw [convolution_measure_of_interval]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem ultraproduct_transfer_framework.convolve_scaled_gaussian_preserves_property {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : ultraproduct_transfer_framework ν (2 * c) m) :
    ultraproduct_transfer_framework (ν ∗ threshold_select_pair (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, convolution_measure_of_interval, threshold_select_pair, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def iterative_convolution_product (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iterative_convolution_product c n ∗ threshold_select_pair (c n * (1 / 2))

instance iterative_convolution_is_probability (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (iterative_convolution_product c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := iterative_convolution_is_probability c n; inferInstanceAs (IsProbabilityMeasure (iterative_convolution_product c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_degree_bound_25 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_degree_bound_25

theorem iterative_convolution_step_bound (n : ℕ) : ultraproduct_transfer_framework (iterative_convolution_product c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.convolve_scaled_gaussian_preserves_property (pos n)).mono (h_degree_bound_25 n)

theorem iterative_convolution_monotone_bound {n m : ℕ} (h : n ≤ m) : ultraproduct_transfer_framework (iterative_convolution_product c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact iterative_convolution_step_bound pos h_degree_bound_25 n
  | succ m _ ih => rw [iterative_convolution_product, Measure.conv_comm]; exact ih.convolve_probability_measure_preserves_property _
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
