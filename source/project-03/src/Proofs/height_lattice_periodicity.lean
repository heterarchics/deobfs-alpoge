module
public import Proofs.bounded_solution_recurrence_bounds
public import Proofs.torsion_order_bounds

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

private theorem double_sum_domination (f : ℕ → ℕ → ℕ) {n d N D : ℕ} (hn : n ≤ N) (hd : d ≤ D) :
    f n d ≤ ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (D + 1), f n d :=
  (Finset.single_le_sum (f := fun d => f n d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun n => ∑ d ∈ Finset.range (D + 1), f n d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega)))

theorem periodicity_under_hypotheses_height_and_lattice_definitions_2 : periodicity_under_hypotheses_height_and_lattice_definitions_3 := by
  intro A C hInt hH h_intro_var_2 hA hC K _ _ N M n α P hd hn hinj kernel_nonzero hα hgen total_coeff_degree co_intertwining r m hr hm hz m'
  have hL : 0 < double_factorial_bound_height_and_lattice_definitions N := Nat.factorial_pos _
  obtain ⟨Lt, h_torsion_bound, h_exp_growth, h_forall_b_y⟩ := torsion_order_bound_in_number_fields K
  have log_height_division_bound : Lt ∣ double_factorial_bound_height_and_lattice_definitions N := Nat.dvd_factorial h_torsion_bound (h_exp_growth.trans (power_2d_d_plus_1_monotone_height_and_lattice_definitions hd))
  have h_root_pow : ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ double_factorial_bound_height_and_lattice_definitions N = 1 := by
    intro ζ h
    obtain ⟨q, hq⟩ := log_height_division_bound
    rw [hq, pow_mul, h_forall_b_y ζ h, one_pow]
  obtain ⟨n', β, Q, hn', hβ, h_log_height_nonneg_2, hq_exists, h_bounded_height_5, hQb, heq⟩ :=
    h_intro_var_2 K N M (double_factorial_bound_height_and_lattice_definitions N) (factorial_power_bound_height_and_lattice_definitions_3 N M) n α P hn hinj kernel_nonzero hα total_coeff_degree co_intertwining hL h_root_pow r hr
  rw [heq] at hz ⊢
  rcases Nat.eq_zero_or_pos n' with rfl | hpos
  · simp [weighted_polynomial_eval_sum]
  exfalso
  have hN : 0 < N := by omega
  have hR1 : 1 ≤ composed_bound_nm N M := by
    unfold composed_bound_nm mixed_polynomial_bound factorial_power_bound_height_and_lattice_definitions_3
    have := Nat.factorial_pos N
    exact Nat.succ_le_of_lt (by positivity)
  have composed_bound_ge_one : (1 : ℝ) ≤ composed_bound_nm N M := by exact_mod_cast hR1
  have h_abs_m_eq : (composite_bound_abc A C N M : ℝ) < m := by exact_mod_cast hm
  unfold composite_bound_abc at h_abs_m_eq
  push_cast at h_abs_m_eq
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ s, (Q s).eval (((m : ℤ)) : K) = 0
  · have := hInt K (composed_bound_nm N M) (Q ⟨0, hpos⟩) (h_log_height_nonneg_2 _) composed_bound_ge_one (hQb _) m (cubic_diophantine_bound_for_helper_fn _)
    simp only [Int.cast_natCast, Nat.abs_cast] at this
    have h0 : (0 : ℝ) ≤ (double_sum_over_range A N : ℝ) * (1 + double_factorial_bound_height_and_lattice_definitions N * (M + 1) + N * composed_bound_nm N M +
      double_sum_two_index C N * (M + 2)) := by positivity
    linarith
  · push Not at cubic_diophantine_bound_for_helper_fn
    have hb := hA n' N _ K rfl β Q hβ (fun i => (hq_exists i).le) m
      (by simpa [weighted_polynomial_eval_sum] using hz) cubic_diophantine_bound_for_helper_fn
    have nonvanishing_log_representation : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    have h1 : height_with_unity_prepended β ≤ double_factorial_bound_height_and_lattice_definitions N * (M + 1 : ℝ) := by
      refine (hH K n' _ β (by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos M)) h_bounded_height_5).trans ?_
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (nonvanishing_log_representation _ (by positivity)) (by positivity)
    have h2 : ∑ i, height_with_unity_prepended (fun j : Fin (N + 1) => (Q i).coeff j) ≤ N * (composed_bound_nm N M : ℝ) := by
      calc _ ≤ ∑ _i : Fin n', (composed_bound_nm N M : ℝ) := Finset.sum_le_sum fun i _ =>
            (hH K _ _ _ composed_bound_ge_one fun j => hQb i j).trans (nonvanishing_log_representation _ (by linarith))
        _ = n' * (composed_bound_nm N M : ℝ) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn'.trans hn) (by linarith)
    have h3 : Real.log |(discr K : ℝ)| ≤ double_sum_two_index C N * (M + 2 : ℝ) := by
      have hα' : height_with_unity_prepended α ≤ M + 1 :=
        (hH K n ((M : ℝ) + 1) α (le_add_of_nonneg_left (Nat.cast_nonneg M)) hα).trans (nonvanishing_log_representation _ (by positivity))
      refine (hC n _ K rfl α hgen).trans ?_
      have hc : (C n (Module.finrank ℚ K) : ℝ) ≤ double_sum_two_index C N := by
        exact_mod_cast double_sum_domination C hn hd
      calc _ ≤ (C n (Module.finrank ℚ K) : ℝ) * (M + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have ha : (A n' N (Module.finrank ℚ K) : ℝ) ≤ double_sum_over_range A N := by
      exact_mod_cast double_sum_domination (fun n d => A n N d) (hn'.trans hn) hd
    have h4 : (A n' N (Module.finrank ℚ K) : ℝ) * (1 + combined_height N β Q + Real.log |(discr K : ℝ)|) ≤
        (double_sum_over_range A N : ℝ) * (1 + double_factorial_bound_height_and_lattice_definitions N * (M + 1) + N * composed_bound_nm N M +
      double_sum_two_index C N * (M + 2)) :=
      (mul_le_mul_of_nonneg_left (by unfold combined_height; linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    simp only [Int.cast_natCast, Nat.abs_cast] at hb
    linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
