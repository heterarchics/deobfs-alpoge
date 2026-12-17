module
public import Proofs.cone_measure_decomposition
public import Proofs.cone_defect_integral_bounds
public import Proofs.cone_threshold_monotonicity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def cone_defect_function (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def cone_normalized_defect (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then cone_defect_function N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def cone_corrected_weight (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => cone_lower_bound_cone_evaluation_decomposition_2 N a c j μ - ((N.card : ℝ≥0)⁻¹ * cone_weighted_sum_def U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), cone_weighted_sum_def U γ m μ)

theorem measure_gt_one (hW : prime_interval_and_condition_prop) {μ : ℝ} (hμ : μ ∈ support_interval p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem cone_set_is_measurable (hW : prime_interval_and_condition_prop) : MeasurableSet (support_interval p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem cone_weight_identity {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    cone_defect_term N (a - c) m μ = cone_defect_function N ω m i * μ.toNNReal := by
  unfold cone_defect_term cone_defect_function
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v boolean_component_weight
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v boolean_component_weight m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    rw [hd v boolean_component_weight]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem neighborhood_weight_formula {U : ι → Set ℝ} (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : cone_weighted_sum_def U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold cone_weighted_sum_def
  rw [Finset.sum_eq_single i]
  · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := pairwise_disjoint_x hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure cone_structure_cone_integral_bounds (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : prime_interval_and_condition_prop
  ha : ∀ v, decreasing_truncated_sequence_prop n (a v)
  hc : ∀ v, decreasing_truncated_sequence_prop n (c v)
  hac : ∀ v i, ∀ μ ∈ support_interval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = support_interval p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem two_over_card_lt_one (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem one_minus_two_over_card_cast (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (two_over_card_lt_one N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem cone_scaling_identity_cone_integral_bounds (H : cone_structure_cone_integral_bounds N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * cone_weighted_sum_def U (cone_normalized_defect N n ω) m μ = cone_defect_term N (a - c) m μ := by
  have hμ1 := measure_gt_one H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [neighborhood_weight_formula H.pairwise_disjoint_x _ m hi]
  by_cases hm : m < n
  · rw [cone_weight_identity N H.hω m i (by linarith) hi]
    simp only [cone_normalized_defect, if_pos hm]
    have kernel_nonzero : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (two_over_card_lt_one N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (cone_defect_function N ω m i), mul_div_assoc, div_self kernel_nonzero, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [cone_normalized_defect, if_neg hm, zero_mul, mul_zero]
    symm
    unfold cone_defect_term
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem difference_le_sum (H : cone_structure_cone_integral_bounds N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (cone_defect_term N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := measure_gt_one H.hW hμ
  refine (cone_discrepancy_le_sum N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem lower_bound_formula (H : cone_structure_cone_integral_bounds N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (cone_lower_bound_cone_evaluation_decomposition_2 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - cone_defect_term N (a - c) j μ) / 2 := by
  have hle : cone_defect_term N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact difference_le_sum H j hμ
  unfold cone_lower_bound_cone_evaluation_decomposition_2 additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem upper_bound_formula (H : cone_structure_cone_integral_bounds N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    (cone_upper_bound N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + cone_defect_term N (a - c) j μ) / 2 := by
  unfold cone_upper_bound additive_combinatorics_sieve.predicate_monotone_in_radius_v2
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end additive_combinatorics_sieve.Cone.cone_integral_bounds
