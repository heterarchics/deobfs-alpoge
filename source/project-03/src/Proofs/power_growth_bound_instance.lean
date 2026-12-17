module
public import Proofs.bounded_solution_recurrence_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial

private theorem power_2d_d_plus_1_monotone_height_and_lattice_definitions {a b : ℕ} (h : a ≤ b) : power_2d_d_plus_1 a ≤ power_2d_d_plus_1 b := by
  unfold power_2d_d_plus_1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem growth_bound_under_hypotheses_instance : growth_bound_under_hypotheses_height_and_lattice_definitions := by
  intro A C hS hN N M
  induction N with
  | zero => intro c u0 _ _; exact ⟨Nat.factorial_pos _, fun k k' _ _ _ => by simp [iterate_recurrence]⟩
  | succ N ih =>
    intro c u0 hc hu
    refine ⟨Nat.factorial_pos _, ?_⟩
    by_cases h : c (Fin.last N) = 0
    · have boolean_component_weight := (ih (fun i => c i.castSucc) (fun i => u0 i.succ) (fun i => hc _) (fun i => hu _)).2
      have hB : cumulative_bound_sum A C N M + 1 ≤ cumulative_bound_sum A C (N + 1) M := by
        unfold cumulative_bound_sum
        rw [Finset.sum_range_succ _ (N + 1)]; omega
      have hd : double_factorial_bound_height_and_lattice_definitions N ∣ double_factorial_bound_height_and_lattice_definitions (N + 1) :=
        Nat.factorial_dvd_factorial (power_2d_d_plus_1_monotone_height_and_lattice_definitions (Nat.factorial_le (Nat.le_succ N)))
      intro k k' hk hk' hm
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
      rw [hS N c u0 h, hS N c u0 h]
      exact boolean_component_weight k k' (by omega) (by omega)
        (Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.of_dvd hd hm))
    · have hB : double_factorial_bound_height_and_lattice_definitions (N + 1) * (composite_bound_abc A C (N + 1) M + 1) ≤ cumulative_bound_sum A C (N + 1) M := by
        unfold cumulative_bound_sum
        rw [Finset.sum_range_succ _ (N + 1)]; omega
      intro k k' hk hk' hm
      exact hN N M c u0 h hc hu k k' (by omega) (by omega) hm

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
