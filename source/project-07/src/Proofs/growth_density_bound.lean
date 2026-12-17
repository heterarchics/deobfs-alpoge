module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace growth_bound_existence

theorem exists_n_growth_bound (C : ℝ) : ∃ N : ℕ, 2 ≤ N ∧ C * N / Real.sqrt (Real.log N) < N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (Real.exp (C ^ 2 + 1)))
  have h2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have exp_nilpotent_intertiner : Real.exp (C ^ 2 + 1) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have h_pos_n : (0 : ℝ) < N := by linarith
  have nonvanishing_log_representation : C ^ 2 + 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt h_pos_n]; exact exp_nilpotent_intertiner
  have hC : |C| < Real.sqrt (Real.log N) := by
    rw [Real.lt_sqrt (abs_nonneg C), sq_abs]; linarith
  have hs : 0 < Real.sqrt (Real.log N) := lt_of_le_of_lt (abs_nonneg C) hC
  refine ⟨N, by exact_mod_cast h2.le, ?_⟩
  rw [div_lt_iff₀ hs]
  calc C * N ≤ |C| * N := mul_le_mul_of_nonneg_right (le_abs_self C) h_pos_n.le
    _ < Real.sqrt (Real.log N) * N := mul_lt_mul_of_pos_right hC h_pos_n
    _ = N * Real.sqrt (Real.log N) := mul_comm _ _

end growth_bound_existence

open growth_bound_existence in
theorem density_implies_missing_natural_holds : density_implies_missing_natural := by
  intro f ⟨C, hC⟩
  by_contra h
  push Not at h
  obtain ⟨N, hN2, hlt⟩ := exists_n_growth_bound C
  set T : Finset ℚ := (Finset.range (N + 1)).image (fun n : ℕ => (n : ℚ)) with hT
  have hcard : T.card = N + 1 :=
    by rw [hT, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hmem : ∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨h n, ?_⟩
    have : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast this
  have hb := hC N (by exact_mod_cast hN2) T hmem
  rw [hcard] at hb
  push_cast at hb
  linarith

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
