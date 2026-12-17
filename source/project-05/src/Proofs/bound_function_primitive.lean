module
public import Proofs.threshold_radical_bounds
public import Proofs.height_bound_coprime
public import Proofs.diophantine_progression_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Polynomial

def bound_function_max_threshold_height_64 (c : ℕ) : ℕ := max (threshold_c c) (max height_one_bound 64)

theorem bound_function_monotone : Monotone bound_function_max_threshold_height_64 :=
  fun _ _ hab => max_le_max (threshold_c_monotone hab) le_rfl

theorem bound_function_primrec : Primrec bound_function_max_threshold_height_64 :=
  Primrec.nat_max.comp threshold_c_primrec (Primrec.const _)

theorem k_bounded_by_K {K : ℕ → ℕ → ℕ → ℕ} (hK : resultant_height_bound_variant K) {n d k y l : ℕ}
    (h : ap_product_is_perfect_power n d k y l) : k < bound_function_max_threshold_height_64 (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := ap_product_cubic_bound hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_witness_44 | h_witness_44
  · obtain rfl : l = 2 := by omega
    have h2 := height_bound_from_square_condition        hn hd hnd hy hH
    have : height_one_bound ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := diophantine_progression_k_bounded_by_64 ⟨hn, hd, hnd, hl, hy⟩ h_witness_44 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end valuation_height_bounds_4
