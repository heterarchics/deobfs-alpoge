module
public import Proofs.additive_sieve_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

def Parameters.interval_indicator_function (g : Parameters) (i₀ i₁ : ℕ) : CoefficientData g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  phi_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def flat_sequence.truncated_function_extension {g : Parameters} {L : ℕ} (t : flat_sequence g L) (iA : ℕ) : CoefficientData g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.min_remainder i else 0
  phi_le_one := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem Parameters.disjoint_supports (g : Parameters) {i j : ℕ} (h : i ≠ j) : Disjoint (g.scaled_indicator i) (g.scaled_indicator j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.h_eta_pos_3.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_pos_x.le
  linarith [hx.2, hx'.1]

theorem Parameters.sum_over_disjoint_supports_at_index (g : Parameters) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.scaled_indicator i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.scaled_indicator b := fun h' => Set.disjoint_left.mp (g.disjoint_supports hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem Parameters.sum_over_disjoint_supports_zero (g : Parameters) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.scaled_indicator i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem Parameters.eq_additive_combinatorics_sieve_3 (g : Parameters) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.interval_indicator_function i₀ i₁).iterative_join = g.interval_indicator_sum i₀ i₁ := by
  funext m μ
  simp only [CoefficientData.iterative_join, Parameters.interval_indicator_sum, Parameters.interval_indicator_function, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem flat_sequence.t_eq_t {g : Parameters} {L : ℕ} (t : flat_sequence g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.truncated_function_extension iA).iterative_join = t.truncated_indicator_sum iA := by
  funext m μ
  simp only [CoefficientData.iterative_join, flat_sequence.truncated_indicator_sum, flat_sequence.truncated_function_extension, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.min_remainder i else 0) then
      (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem CoefficientData.S_satisfies_additive_combinatorics_sieve {g : Parameters} (S : CoefficientData g) : g.consistent_weighting S.iterative_join := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.sum_over_disjoint_supports_at_index (fun i => m < S.f i) S.φ hi hμ).trans
      (g.sum_over_disjoint_supports_at_index (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.sum_over_disjoint_supports_zero (fun i => m < S.f i) S.φ hμ

theorem CoefficientData.S_bounded_by_one {g : Parameters} (S : CoefficientData g) (m : ℕ) (μ : ℝ) : S.iterative_join m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.iterative_join m μ = (if m < S.f i then S.φ i else 0) :=
          g.sum_over_disjoint_supports_at_index (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.phi_le_one i
          · exact zero_le_one
  · push_neg at h
    calc S.iterative_join m μ = 0 := g.sum_over_disjoint_supports_zero (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem CoefficientData.S_is {g : Parameters} (S : CoefficientData g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : decreasing_truncated_sequence_prop n S.iterative_join := by
  refine ⟨fun m => ?_, ⟨1, S.S_bounded_by_one⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold CoefficientData.iterative_join
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold CoefficientData.iterative_join
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold CoefficientData.iterative_join
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem partition_sum_identity {g : Parameters} {L : ℕ} (t : flat_sequence g L) {iA commuting_subalgebra_def : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (h_compat : iA ≤ commuting_subalgebra_def) (htA : commuting_subalgebra_def ≤ g.K) (h1 : ∀ i, iA ≤ i → i < commuting_subalgebra_def → t.amf_construction i = 1)
    (h0 : ∀ i, commuting_subalgebra_def ≤ i → t.amf_construction i = 0) : g.interval_indicator_sum iA commuting_subalgebra_def + t.truncated_indicator_sum iA = t.truncated_indicator_sum g.K := by
  funext m μ
  simp only [Pi.add_apply, flat_sequence.truncated_indicator_sum, Parameters.interval_indicator_sum]
  rw [← Finset.sum_range_add_sum_Ico _ (h_compat.trans htA), add_comm]
  congr 1
  have h_bundle_exists : ∀ i ∈ Finset.Ico iA g.K, t.min_remainder i = if i < commuting_subalgebra_def then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, norm_inv_two_i_complex_le_one⟩ := Finset.mem_Ico.mp hi
    have hz : t.amf_construction (i + L) = 0 := t.zero _ (by omega)
    simp only [flat_sequence.min_remainder, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.min_remainder i then (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < commuting_subalgebra_def then 1 else 0) then (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [h_bundle_exists i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ h_compat htA]
  have h_pow_bound_14 : ∑ i ∈ Finset.Ico commuting_subalgebra_def g.K,
      (if m < (if i < commuting_subalgebra_def then 1 else 0) then (g.scaled_indicator i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [h_pow_bound_14, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end additive_combinatorics_sieve
