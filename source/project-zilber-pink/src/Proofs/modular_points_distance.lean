module

public import Proofs.mod_p_matrix_sum_bounds
public import Proofs.sum_bound_small_integral
public import Proofs.distance_integral_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes)

theorem dist_bound_congruent_points {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (h_u_le_pow13 : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.bounded_prime_predicate ((u : ℚ), 1)) (hu' : D.bounded_prime_predicate ((u' : ℚ), 1)) :
    dist ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
        ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * integrated P D.prime_power_vanishing (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := exists_small_integral P D u hq (R₀ + 1)
  generalize h_sigma_over_sqrt_m : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize eq_i_def : (∫ a, infimum_def P (D.prime_power_vanishing.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← eq_i_def]
    exact MeasureTheory.integral_nonneg fun a => infimum_nonneg P _ _ _
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.bounded_prime_predicate ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((t : ℚ), 1)).is_rat_of))
        ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((s : ℚ), 1)).is_rat_of)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using h_log_height_nonneg_2
    · rw [← eq_i_def]
      exact distance_bound_via_integral P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← h_sigma_over_sqrt_m]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 h_u_le_pow13
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have distance_triangle_ineq := dist_triangle_right ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
    ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of))
    ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((s : ℚ), 1)).is_rat_of))
  have moller_character_formula := dist_nonneg (x := (A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
    (y := (A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of))
  have ha0 := dist_nonneg (x := (A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
    (y := (A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((s : ℚ), 1)).is_rat_of))
  have corollary_Q := dist_nonneg (x := (A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of))
    (y := (A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((s : ℚ), 1)).is_rat_of))
  generalize dist ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
    ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of)) = d at distance_triangle_ineq moller_character_formula ⊢
  generalize dist ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
    ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((s : ℚ), 1)).is_rat_of)) = a at distance_triangle_ineq ha ha0
  generalize dist ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of))
    ((A.pl P).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((s : ℚ), 1)).is_rat_of)) = b at distance_triangle_ineq hb corollary_Q
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ moller_character_formula distance_triangle_ineq 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have h_matrix_eq : (D.is_real_vector : ℝ) ≤ k * R₀ := by exact_mod_cast D_bounded_by_kR0 D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.is_real_vector + 2 * ((R₀ + 1 : ℕ) : ℝ) * integrated P D.prime_power_vanishing (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.is_real_vector + 2 * ((R₀ + 1 : ℕ) : ℝ) * integrated P D.prime_power_vanishing (u : ZMod P) q) / q) / k =
      8 * q * (D.is_real_vector / k) + 4 * (R₀ + 1) * integrated P D.prime_power_vanishing (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.is_real_vector : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ h_k_pos]; linarith
  have h4 : 8 * (q : ℝ) * (D.is_real_vector / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end additive_combinatorics_sieve
