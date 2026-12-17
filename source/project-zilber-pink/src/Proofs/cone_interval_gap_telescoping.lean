module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.Order.cone_interval_gap_telescoping

def cone_interval_gap (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem cone_interval_gap_symmetric (x y s t : ℝ≥0) : cone_interval_gap x y s t = cone_interval_gap s t x y := by
  simp only [cone_interval_gap, min_comm, max_comm]

theorem cone_interval_gap_decomposition {x y s t : ℝ≥0} (hst : s ≤ t) :
    (cone_interval_gap x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [cone_interval_gap, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem cone_interval_gap_zero_when_disjoint {x y s t : ℝ≥0} (h : y ≤ s) : cone_interval_gap x y s t = 0 := by
  unfold cone_interval_gap
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem cone_gap_telescoping_u {u v : ℕ → ℝ≥0} (hu : Antitone u) (boolean_component_weight : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, cone_interval_gap (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => cone_interval_gap_decomposition (boolean_component_weight (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem cone_gap_telescoping_v {u v : ℕ → ℝ≥0} (hu : Antitone u) (boolean_component_weight : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, cone_interval_gap (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [cone_interval_gap_symmetric (u _)]
  exact cone_gap_telescoping_u boolean_component_weight hu h0.symm hN j'

end additive_combinatorics_sieve.Cone.Order.cone_interval_gap_telescoping
