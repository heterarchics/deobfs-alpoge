module
public import Proofs.recursive_height_bound_2

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain

namespace recursive_sequence_exponential_bound

private theorem digit_bound_inequality {a A : ℕ} (hA : threshold_power a 3 ≤ A) : 2 * threshold_power a 1 + 3 ≤ A := by
  have hc : 1000 ≤ threshold_power a 1 := by simp only [threshold_power, pow_one]; omega
  have h3 : threshold_power a 3 = threshold_power a 1 * threshold_power a 1 * threshold_power a 1 := by simp only [threshold_power]; ring
  rw [h3] at hA
  have h4 : 3 * threshold_power a 1 ≤ threshold_power a 1 * threshold_power a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : threshold_power a 1 * threshold_power a 1 ≤ threshold_power a 1 * threshold_power a 1 * threshold_power a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem recursive_sequence_step_identity (a A L i : ℕ) :
    A * (step_three a A L (i + 1) + threshold_power a 1) = A * (A * (step_three a A L i + threshold_power a 1)) + A * (threshold_power a 1 + 2) := by
  simp only [step_three]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * threshold_power a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (step_three a A L i + threshold_power a 1) + A * (threshold_power a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [step_three, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * threshold_power a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [recursive_sequence_step_identity]
    have hA2 : 2 ≤ A := by omega
    set z := A * (step_three a A L i + threshold_power a 1)
    set B := A * (threshold_power a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end recursive_sequence_exponential_bound

theorem recursive_sequence_bound_main : recursive_sequence_exponential_bound := by
  intro a A L n hA hL hn
  have hA' := recursive_sequence_exponential_bound.digit_bound_inequality hA
  have hb := recursive_sequence_exponential_bound.bound hA' hL n
  have hc : n + 1 ≤ threshold_power a 1 := by
    simp only [threshold_power, pow_one]
    omega
  have : threshold_power a 1 + 2 ≤ A * (threshold_power a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain
