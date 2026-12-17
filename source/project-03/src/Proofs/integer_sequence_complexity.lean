module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

private theorem integer_sequence_periodic_zero {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : periodic_zero_pattern f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have infimum_related_value := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem complexity_bound_from_growth_rate : complexity_bound_from_growth := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, morphism_evaluation_at_points⟩ := hper N M c u0 hc hu
  exact integer_sequence_periodic_zero hP morphism_evaluation_at_points hk

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
