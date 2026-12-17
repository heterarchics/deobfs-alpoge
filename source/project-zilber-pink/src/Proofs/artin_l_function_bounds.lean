import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.artin_l_function_characters
import Proofs.character_orthogonality
import Proofs.artine_frobenius_prime_sum
import Proofs.galois_prime_log_expansion

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem unit_character_norm_one_artin_l_function_frobenius (ψ : Gal(L/K) →* ℂˣ) (σ : Gal(L/K)) : ‖((ψ σ : ℂˣ) : ℂ)‖ = 1 :=
  unitary_character_norm_one ψ σ

theorem character_sum_is_real (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) : (fourier_coefficient_sum hr σ n).im = 0 :=
  fourier_coefficient_sum_is_real hr hab σ n

theorem character_sum_real_part_lower_bound (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * weighted_prime_power_log_sum σ n ≤ (fourier_coefficient_sum hr σ n).re :=
  card_gal_times_le_re hr hab σ n

theorem character_sum_deviation_bound (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, ((fourier_coefficient_sum hr σ n).re - (Nat.card Gal(L/K) : ℝ) * weighted_prime_power_log_sum σ n) ≤
      2 * log_discriminant_langlands_hecke_rh L * Real.log x :=
  abelian_galois_sum_bound hr hab σ x hx

theorem nonneg_artin_l_function_frobenius_2 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ weighted_prime_power_log_sum σ n :=
  nonneg_artin_l_function_frobenius_3 σ n

theorem prime_eq_log (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    weighted_prime_power_log_sum σ p = (count_ideals_with_norm_n σ p : ℝ) * Real.log p :=
  at_prime σ hp

theorem times_log_le (σ : Gal(L/K)) (n : ℕ) :
    (count_ideals_with_norm_n σ n : ℝ) * Real.log n ≤ weighted_prime_power_log_sum σ n :=
  counting_times_log_lower_bound σ n

theorem upper_bound_vonMangoldt (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * weighted_prime_power_log_sum σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n :=
  galois_count_times_von_mangoldt_bound σ n

theorem partial_sum_equals_character_sum (σ : Gal(L/K)) (x : ℝ) :
    (height_one_spectrum_counting (arith_frob_set σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (count_ideals_with_norm_n σ n : ℝ) :=
  counting_sum_equals_partial_sum σ x

end

end artin_l_function_frobenius
end invariant_function_structure
