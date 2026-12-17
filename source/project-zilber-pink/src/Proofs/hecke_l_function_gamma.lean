import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.artin_l_function_characters
import Proofs.character_sum_group
import Proofs.galois_complex_places

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem completed_zeta_partial_factorization {K : Type} [Field K] [NumberField K] (c : HeckeCharacter K) (s : ℂ) :
    c.GammaFactors s = Gammaℝ s ^ (nrRealPlaces K - c.real_infinite_places.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.real_infinite_places.card + nrComplexPlaces K) := by
  unfold HeckeCharacter.GammaFactors
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem abelian_L_function_gamma_product (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).GammaFactors s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [completed_zeta_partial_factorization]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (all_characters_finset K L).card = Nat.card Gal(L/K) := card_characters_eq_card_group hab
  have hS := complex_places_count_formula hr hab
  have hle : ∀ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).real_infinite_places.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (choose_artin_l_function hr ψ).real_infinite_places
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have total_coeff_degree : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have l_prime_exists : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ all_characters_finset K L, ((choose_artin_l_function hr ψ).real_infinite_places.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have h_coeff_eq_15 : ∑ ψ ∈ all_characters_finset K L, ((nrRealPlaces K - (choose_artin_l_function hr ψ).real_infinite_places.card +
      nrComplexPlaces K) + (choose_artin_l_function hr ψ).real_infinite_places.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at h_coeff_eq_15
  have h1 : ∑ ψ ∈ all_characters_finset K L, (nrRealPlaces K - (choose_artin_l_function hr ψ).real_infinite_places.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← l_prime_exists] at total_coeff_degree
    rw [← hK, ← hL] at total_coeff_degree
    generalize ∑ ψ ∈ all_characters_finset K L, (nrRealPlaces K - (choose_artin_l_function hr ψ).real_infinite_places.card +
      nrComplexPlaces K) = X at h_coeff_eq_15 ⊢
    generalize ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).real_infinite_places.card = S at h_coeff_eq_15 hS
    generalize Nat.card Gal(L/K) = n at h_coeff_eq_15 hS total_coeff_degree
    generalize nrRealPlaces L = a at total_coeff_degree ⊢
    generalize nrComplexPlaces L = b at total_coeff_degree hS ⊢
    generalize nrRealPlaces K = c at total_coeff_degree h_coeff_eq_15
    generalize nrComplexPlaces K = d at total_coeff_degree h_coeff_eq_15 hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at total_coeff_degree
    rw [e2] at h_coeff_eq_15
    generalize n * c = implies_E at total_coeff_degree h_coeff_eq_15
    generalize n * d = nd at total_coeff_degree h_coeff_eq_15 hS
    omega
  rw [h1, h2]

end

end artin_l_function_frobenius
end invariant_function_structure
