module

public import Proofs.norm_radius_bounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem sum_bound_indicator_plus_v {k : ℕ} (D : matrix_step_function_data_structure A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.total_rank_sum : ℝ)) D.total_rank_sum).indicator 1 a + 2 * R * valuation_at_height_one P (D.mk_step_function_data.step a) (u : ZMod P) q := by
  by_cases ha : a ∈ Set.Ioc (-(D.total_rank_sum : ℝ)) D.total_rank_sum
  · rw [Set.indicator_of_mem ha]
    have h := sum_bound_mod_p P (D.mk_step_function_data.deg a) u hq (2 * R)
    push_cast at h
    have hr := basis_bound_le_one (D.mk_step_function_data.step a)
    have norm_inv_two_rat_le_one : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have add_order_eq_n := nonneg_additive_combinatorics_sieve_5 P (D.mk_step_function_data.deg a) (u : ZMod P) q
    have hsum : ∑ i : Fin q, infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.total_rank_sum : ℝ)) with h1 | h1
      · rw [step_at_most_is_top D h1]
        exact Finset.sum_eq_zero fun i _ => infimum_trivial_top P _ _
      · have h2 : (D.total_rank_sum : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [step_above_is_bottom D h2]
        exact Finset.sum_eq_zero fun i _ => infimum_trivial_bot P _ _
    rw [hsum]
    positivity

theorem exists_small_integral {k : ℕ} (D : matrix_step_function_data_structure A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.total_rank_sum + 2 * R * integrated P D.mk_step_function_data (u : ZMod P) q) / q := by
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a => infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) :=
    fun i => b_step_integrable P D.mk_step_function_data _ _
  have h_indep_gen : Integrable ((Set.Ioc (-(D.total_rank_sum : ℝ)) D.total_rank_sum).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.total_rank_sum : ℝ)) D.total_rank_sum).indicator 1 a :=
    h_indep_gen.const_mul _
  have add_order_eq_n : Integrable fun a : ℝ => 2 * (R : ℝ) * valuation_at_height_one P (D.mk_step_function_data.step a) (u : ZMod P) q :=
    (integrated_integrable P D.mk_step_function_data _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.total_rank_sum + 2 * R * integrated P D.mk_step_function_data (u : ZMod P) q := by
    rw [← integral_finset_sum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.total_rank_sum : ℝ)) D.total_rank_sum).indicator 1 a +
            2 * R * valuation_at_height_one P (D.mk_step_function_data.step a) (u : ZMod P) q) :=
          integral_mono (integrable_finset_sum _ fun i _ => hint i) (hind.add add_order_eq_n)
            fun a => sum_bound_indicator_plus_v P D u hq R a
      _ = 4 * q ^ 2 * D.total_rank_sum + 2 * R * integrated P D.mk_step_function_data (u : ZMod P) q := by
          rw [integral_add hind add_order_eq_n, integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.total_rank_sum := Nat.cast_nonneg _; linarith), integrated]
          ring
  have kernel_nonzero_2 : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le kernel_nonzero_2 (f := fun i : Fin q =>
      ∫ a, infimum_def P (D.mk_step_function_data.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.total_rank_sum + 2 * R * integrated P D.mk_step_function_data (u : ZMod P) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ zero_character_bounded_denominator.ne']
      exact hsum)
  exact ⟨i, hi⟩

end additive_combinatorics_sieve
