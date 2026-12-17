module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3

theorem squarefree_iff_k_free_two_instance : squarefree_iff_x := by
  intro n
  unfold k_free_integer
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  have key : ∀ p : ℕ, ((p : ℤ) ^ 2 ∣ n ↔ p * p ∣ n.natAbs) := fun p => by
    rw [sq, ← Int.natCast_mul, Int.natCast_dvd]
  constructor
  · intro h
    refine ⟨?_, fun p hp hdvd => h p hp ((key p).1 hdvd)⟩
    rintro rfl
    exact h 2 Nat.prime_two (by simp)
  · rintro ⟨-, h⟩ p hp hdvd
    exact h p hp ((key p).2 hdvd)

end bounded_height_framework.squarefree_value_density_3
