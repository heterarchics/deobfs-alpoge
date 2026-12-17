import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.galois_error_prime_ideal_bound
import Proofs.artin_l_function_characters
import Proofs.artin_l_function_bounds
import Proofs.dedekind_zeta_functional_eq
import Proofs.chebyshev_ideal_decomposition
import Proofs.dedekind_zeta_ideal_counts

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem bound_on_prime_power_coefficient (σ : Gal(L/K)) (n : ℕ) :
    (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) ≤
      conjugacy_class_density σ * Module.finrank ℚ L * (if IsPrimePow n then (1 : ℝ) else 0) := by
  have hG : (0 : ℝ) < Nat.card Gal(L/K) := by exact_mod_cast Nat.card_pos
  have hC : (1 : ℝ) ≤ ({τ | IsConj σ τ} : Set Gal(L/K)).ncard := by
    have : 0 < ({τ | IsConj σ τ} : Set Gal(L/K)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨σ, IsConj.refl σ⟩
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ Module.finrank ℚ L := by positivity
  have hD : (0 : ℝ) ≤ conjugacy_class_density σ * Module.finrank ℚ L := by
    unfold conjugacy_class_density; positivity
  rcases lt_or_ge n 2 with hn | hn
  · have h0 : artin_l_function_frobenius.count_ideals_with_norm_n σ n = 0 := by
      unfold artin_l_function_frobenius.count_ideals_with_norm_n
      convert Set.ncard_empty (HeightOneSpectrum (𝓞 K)) using 2
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ boolean_component_weight
      interval_cases n
      · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 boolean_component_weight)
      · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 boolean_component_weight)
    rw [h0]; simp only [Nat.cast_zero]
    split_ifs <;> nlinarith
  · have nonvanishing_log_representation : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h1 := artin_l_function_frobenius.times_log_le σ n
    have h2 := artin_l_function_frobenius.upper_bound_vonMangoldt σ n
    have hc0 : (0 : ℝ) ≤ artin_l_function_frobenius.count_ideals_with_norm_n σ n := Nat.cast_nonneg _
    have h3 : (Nat.card Gal(L/K) : ℝ) * ((artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) * Real.log n) ≤
        Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hG.le) h2
    split_ifs with hpp
    · have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have h4 : (Nat.card Gal(L/K) : ℝ) * (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) ≤ Module.finrank ℚ L := by
        have : (Nat.card Gal(L/K) : ℝ) * (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) * Real.log n ≤
            Module.finrank ℚ L * Real.log n := by
          nlinarith [mul_le_mul_of_nonneg_left hΛ hL]
        exact le_of_mul_le_mul_right this nonvanishing_log_representation
      have h5 : (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) ≤ Module.finrank ℚ L / Nat.card Gal(L/K) := by
        rw [le_div_iff₀ hG]; linarith
      have reduction_coordinate_height_dichotomy : Module.finrank ℚ L / (Nat.card Gal(L/K) : ℝ) ≤
          conjugacy_class_density σ * Module.finrank ℚ L := by
        unfold conjugacy_class_density
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hG]
        nlinarith
      linarith
    · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp
      rw [hΛ, mul_zero] at h3
      have : (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) * Real.log n ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hG hcon]
      have : (artin_l_function_frobenius.count_ideals_with_norm_n σ n : ℝ) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith [mul_pos hcon nonvanishing_log_representation]
      simp only [mul_zero]
      exact this

theorem bound_on_partial_sum_coefficients (σ : Gal(L/K)) (x : ℝ) (hx : 0 ≤ x) :
    (height_one_spectrum_counting (arith_frob_set σ) x : ℝ) ≤
      conjugacy_class_density σ * Module.finrank ℚ L * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
  rw [artin_l_function_frobenius.partial_sum_equals_character_sum, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have := bound_on_prime_power_coefficient σ n
  split_ifs at this ⊢ <;> simpa using this

end zeta_zero_counting_bounds
end invariant_function_structure
