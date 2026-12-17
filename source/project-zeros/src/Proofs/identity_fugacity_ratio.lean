import Mathlib
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

theorem identity_end_fugacity (n : ℕ) (hn : 0 < n) :
    finite_kernel_image_at_n (1 : AddMonoid.End ℤ) n ∧ rational_cardinality_ratio (1 : AddMonoid.End ℤ) n = n := by
  have existence_of_differentiable_determinant_function : (1 - (1 : AddMonoid.End ℤ)).ker = ⊤ := by
    rw [sub_self]
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact AddMonoidHom.mem_ker.mpr rfl
  have hN : ∀ x : ℤ, sum_of_iterated_endomorphism (1 : AddMonoid.End ℤ) n x = (n : ℤ) * x := by
    intro x
    simp [sum_of_iterated_endomorphism, Finset.sum_apply]
  have hrange : (sum_of_iterated_endomorphism (1 : AddMonoid.End ℤ) n).range = AddSubgroup.zmultiples (n : ℤ) := by
    ext x
    simp only [AddMonoidHom.mem_range, hN, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, hN y⟩
  have h_iterated_ker : (sum_of_iterated_endomorphism (1 : AddMonoid.End ℤ) n).ker = ⊥ := by
    ext x
    rw [AddSubgroup.mem_bot]
    show sum_of_iterated_endomorphism (1 : AddMonoid.End ℤ) n x = 0 ↔ x = 0
    rw [hN]
    have : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
    intro h
    omega
  have c0 : Nat.card (quotient_ker_one_minus_sigma_mod_range (1 : AddMonoid.End ℤ) n) = n := by
    show AddSubgroup.relIndex _ _ = n
    rw [existence_of_differentiable_determinant_function, AddSubgroup.relIndex_top_right, hrange, Int.index_zmultiples, Int.natAbs_natCast]
  have c1 : Nat.card (quotient_ker_sum_mod_range_one_minus_sigma (1 : AddMonoid.End ℤ) n) = 1 := by
    show AddSubgroup.relIndex _ _ = 1
    rw [h_iterated_ker, AddSubgroup.relIndex_bot_right]
  refine ⟨⟨Nat.finite_of_card_ne_zero (by rw [c0]; omega),
    Nat.finite_of_card_ne_zero (by rw [c1]; omega)⟩, ?_⟩
  unfold rational_cardinality_ratio
  rw [c0, c1]
  simp

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
