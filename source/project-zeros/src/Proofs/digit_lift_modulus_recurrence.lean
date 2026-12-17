module
public import Proofs.modular_data_recursive_lift

@[expose] public section

open scoped BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

namespace modular_data_structure
variable (L : modular_data_structure)

theorem digit_range_in_zmod {q : ℕ} [NeZero q] (X : product_finite_type → ZMod q) (ω : product_finite_type) : 0 ≤ lift_vec_to_O X ω ∧ lift_vec_to_O X ω < q := by
  simp only [lift_vec_to_O]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem M_recursive_step {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem partial_sum_modulus_formula (j : ℕ) (hj : j ≤ L.n) (ω : product_finite_type) :
    L.recursive_lift_sequence j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * lift_vec_to_O (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * lift_vec_to_O L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [recursive_lift_sequence, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := digit_range_in_zmod L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [recursive_lift_sequence]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.M_recursive_step hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * lift_vec_to_O (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * lift_vec_to_O L.Z ω
    have hasFDeriv_re_of_hasDerivAt : lift_vec_to_O (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (lift_vec_to_O (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [hasFDeriv_re_of_hasDerivAt, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * lift_vec_to_O (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * lift_vec_to_O (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem digit_congruence_respects_index {a a' : ℕ} (h : a = a') (ω : product_finite_type) : lift_vec_to_O (L.X a) ω = lift_vec_to_O (L.X a') ω := by
  subst h
  rfl

theorem full_sum_modulus_formula (ω : product_finite_type) :
    L.lambda_at_least_100 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * lift_vec_to_O (L.X k) ω + (L.s : ℤ) ^ L.n * lift_vec_to_O L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold lambda_at_least_100
  rw [Nat.sub_zero, L.partial_sum_modulus_formula L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.digit_congruence_respects_index (show L.n - L.n + i = i by omega) ω]

end modular_data_structure
end additive_combinatorics_sieve
