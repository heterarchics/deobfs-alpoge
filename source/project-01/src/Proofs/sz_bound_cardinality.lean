import Proofs.transcendence_size_config
import Proofs.diophantine_growth_bounds

namespace bounded_height_framework_2.hilbert_nullstellensatz_core.transcendence_size_parameter

@[reducible] def sz_bound_construct (a : ℕ) : size_bound_class where
  sz := eventually_rat_approximation_pow4.tower_exponent_fn a
  sigma_tendsto_at_top k := by
    have h : (2 * k + 2) ^ 8 ≤ eventually_rat_approximation_pow4.tower_exponent_fn a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  exists_floor_interval d n M := min (weighted_degree_support.bound_d_n_M d n M) (scaled_recursive_bound d n M)
  block_count_ceil_ratio_bound _ _ _ := min_le_right _ _

def cardinality_bounded_property : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @good_state_structure (sz_bound_construct a) ι κ φ _ _ _ n s k

end bounded_height_framework_2.hilbert_nullstellensatz_core.transcendence_size_parameter
