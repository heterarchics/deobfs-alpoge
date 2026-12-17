module

public import Proofs.power_divisibility_squarefree

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial Finset

open scoped Classical in
private lemma bounded_roots_counting_inequality {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | k_th_power_free k (f.eval m)}.Finite) (N H : ℕ) :
    count_kth_power_divisor_interval f k N H ≤ hfin.toFinset.card := by
  unfold count_kth_power_divisor_interval
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem main_theorem_18 : power_divisibility_chain_two_implies_third := by
  intro h_rho_short hpos f hf k hk hloc
  have hc : 0 < singular_series_density f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | k_th_power_free k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := h_rho_short f hf k hk 1 one_pos (singular_series_density f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / singular_series_density f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have h_factorization_7 : (count_kth_power_divisor_interval f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast bounded_roots_counting_inequality hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have ideal_restriction_norm_bound := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end valuation_height_bounds_4
