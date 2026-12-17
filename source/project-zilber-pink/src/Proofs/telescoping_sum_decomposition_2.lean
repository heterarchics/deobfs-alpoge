module
public import Proofs.additive_sieve_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

private theorem eval_additive_combinatorics_sieve (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    extract_fin_option j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold extract_fin_option
  split_ifs <;> rfl

private theorem Parameters.beta_exp_in_interval (g : Parameters) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.scaled_indicator i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) g.beta_pos_x
  nlinarith [g.h_eta_pos_3]

private theorem Parameters.interval_index_unique_additive_combinatorics_sieve (g : Parameters) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.scaled_indicator i) (h' : μ ∈ g.scaled_indicator i') :
    i = i' := by
  have key : ∀ {k l : ℕ}, k < l → μ ∈ g.scaled_indicator k → μ ∈ g.scaled_indicator l → False := by
    intro k l exists_compatible_beta hk hl
    have kl_lower_bound : ((k : ℝ) + 1) ≤ l := by exact_mod_cast exists_compatible_beta
    have : g.β * Real.exp ((k + 1) * g.η) ≤ g.β * Real.exp (l * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right kl_lower_bound g.h_eta_pos_3.le))
        g.beta_pos_x.le
    exact absurd (hk.2.trans this) (not_le.mpr hl.1)
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

private theorem telescoping_sum_indicator {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · have h1 : ¬ m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_left h.le, max_eq_left (by omega : k + 1 ≤ m)]
      simp
    · have h1 : m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_right h, max_eq_right (by omega : m ≤ k + 1), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

theorem Parameters.consistent_weighting.telescoped_sum_decomposition {g : Parameters} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hg : g.consistent_weighting a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        extract_fin_option (p.2 + 1) (g.scaled_indicator p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have hR : R ∈ g.scaled_indicator i₀ := g.beta_exp_in_interval i₀
      have complex_sign_to_zmod2 : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * extract_fin_option (j + 1) (g.scaled_indicator i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [eval_additive_combinatorics_sieve, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl complex_sign_to_zmod2, telescoping_sum_indicator (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R hR]
      have hz : a (max m n) R = 0 := by rw [ha.2.2.2 (max m n) (le_max_right m n)]; rfl
      simp only [hz, tsub_zero]
    · intro i hi kernel_nonzero
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : μ ∉ g.scaled_indicator i := fun h => kernel_nonzero (g.interval_index_unique_additive_combinatorics_sieve h hμ)
      rw [eval_additive_combinatorics_sieve, Set.indicator_of_notMem hnot]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [eval_additive_combinatorics_sieve, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

end additive_combinatorics_sieve
