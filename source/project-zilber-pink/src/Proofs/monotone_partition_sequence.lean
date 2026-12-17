module
public import Proofs.exponential_eta_beta

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

namespace monotone_partition_indicator

theorem monotone_partition_indicator_sum {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end monotone_partition_indicator

namespace flat_sequence
variable {g : Parameters} {L : ℕ} (t : flat_sequence g L)

theorem sequence_monotone_in_range {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.min_remainder i ≤ t.min_remainder j := by
  unfold min_remainder
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem sequence_bounded_by_n (i : ℕ) : t.min_remainder i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem threshold_index_existence (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.min_remainder i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.min_remainder i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.sequence_monotone_in_range hai hi)

end flat_sequence

theorem flat_sequence.monotone_partition_measure_decomposition {g : Parameters} {L : ℕ} (t : flat_sequence g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.beta_times_exponential L ∧
      t.truncated_indicator_sum L = ∑ d ∈ Finset.range n', extract_fin_option (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a h_a_le_l ha using t.threshold_index_existence
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with h_x_def
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.h_eta_pos_3.le)) g.beta_pos_x.le
  have a_is_monotone : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (h_a_le_l d).trans (not_lt.mp h)
  have a_ne_top : a n' = L := by
    refine le_antisymm (h_a_le_l n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.sequence_bounded_by_n (a n')
    omega
  have pm_intertwining : Monotone fun d => x (a d) := hx.comp a_is_monotone
  have bound_second : ∀ i, g.scaled_indicator i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [Parameters.scaled_indicator, x]
  refine ⟨fun d => x (a d), pm_intertwining, fun d => ?_, fun d => ⟨a d, h_a_le_l d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [a_ne_top]
    rfl
  · funext m μ
    have hL' : t.truncated_indicator_sum L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [flat_sequence.truncated_indicator_sum]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.min_remainder i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [bound_second]
      exact monotone_partition_indicator.monotone_partition_indicator_sum hx (h_a_le_l m) μ
    rw [hL']
    simp only [Finset.sum_apply, extract_fin_option, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [monotone_partition_indicator.monotone_partition_indicator_sum pm_intertwining hmn μ, a_ne_top]
    · have ham : a m = L := le_antisymm (h_a_le_l m) (a_ne_top ▸ a_is_monotone (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end additive_combinatorics_sieve
