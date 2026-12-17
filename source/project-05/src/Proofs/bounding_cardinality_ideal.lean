import Proofs.counting_param_setup
import Proofs.ramsey_complexity_bounds

namespace bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data

@[reducible] def bounding_function_construction (a : ℕ) : size_bound_class where
  sz := tower_data_probabilistic_independence_bounds.tower_exponent_fn a
  sigma_tendsto_at_top k := by
    have h : (2 * k + 2) ^ 8 ≤ tower_data_probabilistic_independence_bounds.tower_exponent_fn a k :=
      Nat.pow_le_pow_right (by omega) ((show 8 ≤ 3 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega

def cardinality_bounded_property : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @good_state_structure (bounding_function_construction a) ι κ φ _ _ _ n s k

end bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data
