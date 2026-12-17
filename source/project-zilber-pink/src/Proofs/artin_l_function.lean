import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem artin_l_trivial_ideal (ψ : Gal(M/K) →* ℂˣ) : L_function_partial_product K M ψ ⊤ = 1 := by
  unfold L_function_partial_product
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem artin_l_multiplicative (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (left_kernel_of_one_minus_eps : J ≠ ⊥) :
    L_function_partial_product K M ψ (I * J) = L_function_partial_product K M ψ I * L_function_partial_product K M ψ J := by
  unfold L_function_partial_product
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using left_kernel_of_one_minus_eps),
    Multiset.map_add, Multiset.prod_add]

theorem frobenius_artin_reciprolog_compatibility (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : L_function_partial_product K M ψ p = ψ (main_conclusion_under_induction K M p) := by
  unfold L_function_partial_product
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem unit_norm_of_artin_character (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖L_function_partial_product K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have house_pow_le_pow_house : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one house_pow_le_pow_house Nat.card_pos.ne'
  unfold L_function_partial_product
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end artin_l_frobenius

end invariant_function_structure
