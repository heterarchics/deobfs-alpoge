module
public import Proofs.squarefree_gap_sums

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace weighted_sum_bounds_2

private theorem real_pow_monotone_bound {A : ℝ} {a g G : ℕ} (hAa : A ≤ a) (hg : 1 ≤ g) (h_g_dominates : g ≤ G) :
    (g : ℝ) ^ A ≤ (G : ℝ) ^ a := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  calc (g : ℝ) ^ A ≤ (g : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hg' hAa
    _ = (g : ℝ) ^ a := Real.rpow_natCast _ _
    _ ≤ (G : ℝ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_g_dominates) _

private theorem weighted_sum_difference_bound {A : ℝ} {a j G : ℕ} (hAa : A ≤ a) (u v : ℕ → ℝ)
    (huv : ∀ g ∈ Finset.Icc 1 G,
      |u g - v g| ≤ 1 / (((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1)) :
    |(∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * u g) - ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * v g| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  set D : ℝ := ((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1 with hD
  have discriminant_pos : 0 < D := by positivity
  rw [← Finset.sum_sub_distrib]
  calc |∑ g ∈ Finset.Icc 1 G, ((g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g)|
      ≤ ∑ g ∈ Finset.Icc 1 G, |(g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Finset.Icc 1 G, (G : ℝ) ^ a * (1 / D) := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨hg1, h_g_dominates⟩ := Finset.mem_Icc.1 hg
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul (real_pow_monotone_bound hAa hg1 h_g_dominates) (huv g hg) (abs_nonneg _)
          (by positivity)
    _ = (G : ℝ) ^ (a + 1) / D := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_succ]
        push_cast
        ring
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ discriminant_pos (by positivity), hD]
        push_cast
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) G) (a + 1)]

private theorem ratio_upper_bound_weighted_sum_bounds_2 {T K : ℝ} {a j x N G : ℕ} (hx : 1 ≤ x)
    (hT : T ≤ (x : ℝ) ^ (a + 1) + K * N / G) (hN : 8 * (j + 1) * x ^ (a + 1) ≤ N)
    (hK : 8 * ((j : ℝ) + 1) * K ≤ G) (hG : 1 ≤ G) :
    T / N ≤ 1 / (4 * ((j : ℝ) + 1)) := by
  have hx' : (1 : ℝ) ≤ (x : ℝ) ^ (a + 1) := one_le_pow₀ (by exact_mod_cast hx)
  have hN' : 8 * ((j : ℝ) + 1) * (x : ℝ) ^ (a + 1) ≤ N := by exact_mod_cast hN
  have norm_pos_x : (0 : ℝ) < G := by exact_mod_cast hG
  have h_pos_n : (0 : ℝ) < N := by nlinarith
  have hKN : K * N / G * (8 * ((j : ℝ) + 1)) ≤ N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ norm_pos_x]
    nlinarith
  rw [div_le_div_iff₀ h_pos_n (by positivity)]
  nlinarith

private theorem sum_difference_triangle_bound {H H' T T' J : ℝ} (left_kernel_of_one_minus_eps : 0 < J) (hH : |H - H'| ≤ 1 / (2 * J))
    (hT : 0 ≤ T) (analytic_approx : T ≤ 1 / (4 * J)) (hT' : 0 ≤ T') (not_in_t1 : T' ≤ 1 / (4 * J)) :
    |(H + T) - (H' + T')| ≤ 1 / J := by
  have hsplit : (H + T) - (H' + T') = (H - H') + (T - T') := by ring
  have h_indep_family : |T - T'| ≤ 1 / (4 * J) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hsum : 1 / (2 * J) + 1 / (4 * J) ≤ 1 / J := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) left_kernel_of_one_minus_eps]
    nlinarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end weighted_sum_bounds_2

open weighted_sum_bounds_2 in
theorem main_result_62 : weighted_sum_bounds_2 := by
  intro c hsplit htail hpat a A hA hAa j N N' hN hN'
  set G := summation_upper_bound a j with h_zero
  set x := cubic_form_sq_plus_one c (a + 2) with h_x_def
  have hG : 1 ≤ G := by simp [h_zero, summation_upper_bound]
  have hx : 1 ≤ x := by simp [h_x_def, cubic_form_sq_plus_one]
  have hstart : ∀ g ≤ G, factorial_weighted_expression g (2 * (j + 1) * G ^ (a + 1)) ≤ composite_arithmetic_expression c a j := by
    intro g hg
    rw [composite_arithmetic_expression]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f := fun g => factorial_weighted_expression g (2 * (j + 1) * G ^ (a + 1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  have ideal_restriction_norm_bound : ∀ M, composite_arithmetic_expression c a j ≤ M → 8 * (j + 1) * x ^ (a + 1) ≤ M := fun M hM =>
    le_trans (by rw [composite_arithmetic_expression]; exact Nat.le_add_right _ _) hM
  have hK : 8 * ((j : ℝ) + 1) * (2 ^ (a + 3) * (2 * (exponential_bound_k_equal_sums_powers_main (a + 2) : ℝ))) ≤ G := by
    rw [h_zero, summation_upper_bound]
    push_cast
    nlinarith
  have hhead : ∀ M : ℕ, (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
      ({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ)) / M =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        (({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) / M) := by
    intro M
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
  have error_term_bound : ∀ M, composite_arithmetic_expression c a j ≤ M →
      0 ≤ (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < first_squarefree_gap m, (first_squarefree_gap m : ℝ) ^ A) / M ∧
      (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < first_squarefree_gap m, (first_squarefree_gap m : ℝ) ^ A) / M ≤
        1 / (4 * ((j : ℝ) + 1)) := fun M hM =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _), ratio_upper_bound_weighted_sum_bounds_2 hx (htail a A hA hAa G M hG) (ideal_restriction_norm_bound M hM) hK hG⟩
  rw [hsplit A G N, hsplit A G N', hhead N, hhead N']
  refine sum_difference_triangle_bound (by positivity) (weighted_sum_difference_bound hAa _ _ fun g hg => ?_)
    (error_term_bound N hN).1 (error_term_bound N hN).2 (error_term_bound N' hN').1 (error_term_bound N' hN').2
  obtain ⟨hg1, h_g_dominates⟩ := Finset.mem_Icc.1 hg
  exact hpat g hg1 _ N N' ((hstart g h_g_dominates).trans hN) ((hstart g h_g_dominates).trans hN')

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
