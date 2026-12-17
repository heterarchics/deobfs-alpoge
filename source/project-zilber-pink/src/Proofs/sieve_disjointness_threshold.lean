module
public import Mathlib
public import Proofs.sieve_parameter_context
public import Proofs.clamped_ramp_bounds
public import Proofs.threshold_count_depth_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory

noncomputable section
namespace additive_combinatorics_sieve.sieve_disjointness_and_threshold_equivalence

open additive_combinatorics_sieve.CoefficientData

theorem sieve_levels_disjoint {g : additive_combinatorics_sieve.Parameters} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.scaled_indicator i) (hj : μ ∈ g.scaled_indicator j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.scaled_indicator p → μ ∈ g.scaled_indicator q → False := by
    intro p q hpq hp hq
    unfold Parameters.scaled_indicator at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.h_eta_pos_3.le)
    have := mul_le_mul_of_nonneg_left he g.beta_pos_x.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem weight_function_bounded_sieve_disjointness_and_threshold_equivalence (A a : ℕ) (x : ℝ) : 0 ≤ additive_combinatorics_sieve.orbit_set_def A a x ∧ additive_combinatorics_sieve.orbit_set_def A a x ≤ 1 := by
  unfold additive_combinatorics_sieve.orbit_set_def
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem threshold_implication_forward {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < weighted_log_sum_definition B y d) : d < threshold_time B c y := by
  have total_degree_le_n : d < four_times_b_plus_one B := by
    by_contra hd
    rw [not_lt] at hd
    have h_bit_decode_eq : (four_times_b_plus_one B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ four_times_b_plus_one B := by
        unfold four_times_b_plus_one
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (four_times_b_plus_one B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [vanishes_large_index_depth_threshold_counting hy h_bit_decode_eq] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (four_times_b_plus_one B)).filter fun i => c < weighted_log_sum_definition B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (antitone_in_mu B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold threshold_time count_above_threshold_depth_threshold_counting
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem threshold_implication_reverse {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < threshold_time B c y) :
    c < weighted_log_sum_definition B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (four_times_b_plus_one B)).filter fun i => c < weighted_log_sum_definition B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra fiber_product_construction
    rw [not_lt] at fiber_product_construction
    have := antitone_in_mu B y fiber_product_construction
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold threshold_time count_above_threshold_depth_threshold_counting at h
  rcases le_total 1 (((Finset.range (four_times_b_plus_one B)).filter fun i => c < weighted_log_sum_definition B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end additive_combinatorics_sieve.sieve_disjointness_and_threshold_equivalence
