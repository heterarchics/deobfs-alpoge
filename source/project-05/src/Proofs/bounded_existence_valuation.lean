module
public import Proofs.radical_valuation_height
public import Proofs.bounded_k_perfect_power
public import Proofs.factorial_coprime_bounds

@[expose] public section

namespace valuation_height_bounds_4

theorem bounded_existence_valuation_height_bounds_5 (hF : coprime_value_lower_bound) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, ap_product_is_perfect_power n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := cubic_bound_under_hF hF
  obtain ⟨K₃, h₃⟩ := bounded_k_under_conditions
  obtain ⟨K₂, h₂⟩ := bounded_solution_existence_valuation_height_bounds_5
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with h_witness_44 | h_witness_44
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ h_witness_44 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end valuation_height_bounds_4
