module
public import Proofs.squarefree_gap_density_5

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace z_smooth_run_2

def z_smooth (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def z_smooth_run (z g m : ℕ) : Prop :=
  z_smooth z m ∧ z_smooth z (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ z_smooth z (m + i)

theorem z_smooth_factorial_shift (z n : ℕ) :
    z_smooth z (n + z.factorial ^ 2) ↔ z_smooth z n := by
  unfold z_smooth
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem z_smooth_run_factorial_shift (z g m : ℕ) :
    z_smooth_run z g (m + z.factorial ^ 2) ↔ z_smooth_run z g m := by
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [z_smooth_run, e, z_smooth_factorial_shift]

theorem squarefree_iff_no_prime_square_divides (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem squarefree_eq_z_smooth_no_large_prime_square {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ z_smooth z (m + i) := by
  rw [squarefree_iff_no_prime_square_divides]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem first_squarefree_gap_characterization (sieve_nonzero_cond : first_squarefree_gap_spec) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ first_squarefree_gap m = g) ↔ z_smooth_run z g m := by
  have e := squarefree_eq_z_smooth_no_large_prime_square H
  have e0 : Squarefree m ↔ z_smooth z m := by simpa using e 0 (Nat.zero_le g)
  rw [sieve_nonzero_cond m g hg, z_smooth_run, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem analytic_bound_g_z_M_N {g z M N : ℕ} {η : ℝ} (hη : 0 < η) (hz : 2 * ((g : ℝ) + 1) / η < z)
    (hM : 8 * ((g : ℝ) + 1) ^ 2 / η ^ 2 < M) (hN : M + g ≤ N) :
    ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) ≤ η * N := by
  set c : ℝ := (g : ℝ) + 1 with h_c_def
  have hc : 0 < c := by positivity
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzpos : (0 : ℝ) < z := lt_trans (by positivity) hz
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have h_g_le_n : (g : ℝ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
  rw [div_lt_iff₀ hη] at hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h1 : c * ((N : ℝ) / z) ≤ η * N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hzpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) valuation_bound_submodule_2]
  have h3 : 8 * c ^ 2 ≤ η ^ 2 * N := by nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have h4 : c ^ 2 * (N + g) ≤ (η * N / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 valuation_bound_submodule_2, mul_le_mul_of_nonneg_left h_g_le_n (sq_nonneg c)]
  have h2 : c * Real.sqrt (N + g) ≤ η * N / 2 := by
    calc c * Real.sqrt (N + g) = Real.sqrt (c ^ 2 * (N + g)) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt ((η * N / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = η * N / 2 := Real.sqrt_sq (by positivity)
  rw [mul_add]
  linarith

end z_smooth_run_2

open z_smooth_run_2 in
theorem main_implication_chain_3_holds_squarefree_gap_density : z_smooth_run_2 := by
  intro sieve_nonzero_cond hper h_poly_exists h_vanishing_graded g hg
  refine h_poly_exists (fun m => Squarefree m ∧ first_squarefree_gap m = g) fun η hη => ?_
  obtain ⟨z, hz⟩ := exists_nat_gt (2 * ((g : ℝ) + 1) / η)
  have coordinate_satisfies_H : 1 ≤ z := by
    have h0 : (0 : ℝ) < z := lt_trans (by positivity) hz
    have : 0 < z := by exact_mod_cast h0
    omega
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((g : ℝ) + 1) ^ 2 / η ^ 2)
  refine ⟨z_smooth_run z g, _, hper _ _ (by positivity) (z_smooth_run_factorial_shift z g), M + g,
    fun N hN => ?_⟩
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ ((Squarefree m ∧ first_squarefree_gap m = g) ↔ z_smooth_run z g m)}.ncard : ℝ)
      ≤ ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Set.finite_Iic N).subset fun m hm => hm.2.1))
        rintro m ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra H
        exact h3 (first_squarefree_gap_characterization sieve_nonzero_cond hg H)
    _ ≤ (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := h_vanishing_graded z g N coordinate_satisfies_H
    _ ≤ η * N := analytic_bound_g_z_M_N hη hz hM hN

end bounded_height_framework.squarefree_gap_density
