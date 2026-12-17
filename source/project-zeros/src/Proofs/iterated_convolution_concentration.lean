module
public import Proofs.symmetric_two_point_measure

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution

def ultraproduct_transfer_framework (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem ultraproduct_transfer_framework.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : ultraproduct_transfer_framework ν g m) (le : g' ≤ g) : ultraproduct_transfer_framework ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith : a + g' ≤ a + g))).trans (h a)

theorem convolution_interval_measure (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  ext y
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem ultraproduct_transfer_framework.concentration_convolution_probability {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : ultraproduct_transfer_framework ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : ultraproduct_transfer_framework (μ ∗ ν) g m := fun a => by
  rw [convolution_interval_measure]
  exact (lintegral_mono fun x => h _).trans (by simp)

theorem ultraproduct_transfer_framework.concentration_scaled_convolution {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : ultraproduct_transfer_framework ν (2 * c) m) :
    ultraproduct_transfer_framework (ν ∗ threshold_select_pair (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, convolution_interval_measure, threshold_select_pair, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  have e1 : a - -(c * (1 / 2)) = a - c * (1 / 2) + c := by ring
  have e2 : a - c * (1 / 2) + c + c = a - c * (1 / 2) + 2 * c := by ring
  have hb := h (a - c * (1 / 2))
  rw [← e2, ← Ico_union_Ico_eq_Ico (show a - c * (1 / 2) ≤ a - c * (1 / 2) + c by linarith)
      (show a - c * (1 / 2) + c ≤ a - c * (1 / 2) + c + c by linarith),
    measure_union Ico_disjoint_Ico_same measurableSet_Ico] at hb
  rw [e1]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hb 2)
  simp only [smul_eq_mul, one_div, ENNReal.div_eq_inv_mul]

def iterative_convolution_product (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iterative_convolution_product c n ∗ threshold_select_pair (c n * (1 / 2))

instance iterated_gaussian_is_probability_measure (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (iterative_convolution_product c n)
  | 0 => by rw [iterative_convolution_product]; infer_instance
  | n + 1 => by have := iterated_gaussian_is_probability_measure c n; rw [iterative_convolution_product]; infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (h_degree_bound_29 : ∀ n, 2 * c (n + 1) ≤ c n)
include pos h_degree_bound_29

theorem iterated_gaussian_concentration (n : ℕ) : ultraproduct_transfer_framework (iterative_convolution_product c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => intro a; rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.concentration_scaled_convolution (pos n)).mono (h_degree_bound_29 n)

theorem measure_bound_for_iterative_convolution_product {n m : ℕ} (h : n ≤ m) : ultraproduct_transfer_framework (iterative_convolution_product c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact iterated_gaussian_concentration pos h_degree_bound_29 n
  | succ m _ ih =>
    show ultraproduct_transfer_framework (iterative_convolution_product c m ∗ threshold_select_pair (c m * (1 / 2))) _ _
    rw [Measure.conv_comm]
    exact ih.concentration_convolution_probability _
end entropy_decomposition_determinant.probabilistic_independence_bounds.one_point_lattice_measure_convolution
