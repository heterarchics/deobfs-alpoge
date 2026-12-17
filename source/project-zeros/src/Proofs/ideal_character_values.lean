import Mathlib
import Proofs.hecke_character_lseries
import Proofs.sign_and_coprime_ideals
import Proofs.finite_units_characters

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
noncomputable def ideal_character_value (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I ≠ ⊥ ∧ IsCoprime I m then (χ (mk_coprime_ideal_class h) : ℂ) else 0

noncomputable def real_places_of_character (χ : coprime_ideal_quotient_type K M m →* ℂˣ) : Finset {v : InfinitePlace K // v.IsReal} :=
  (hecke_char_product_formula χ).choose

theorem ideal_char_at_top_equals_one (χ : coprime_ideal_quotient_type K M m →* ℂˣ) : ideal_character_value χ ⊤ = 1 := by
  unfold ideal_character_value
  rw [dite_eq_left (top_ideal_coprime m), mk_top_ideal_eq_one, map_one, Units.val_one]

theorem ideal_char_multiplicative (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (I J : Ideal (𝓞 K)) :
    ideal_character_value χ (I * J) = ideal_character_value χ I * ideal_character_value χ J := by
  unfold ideal_character_value
  by_cases hI : I ≠ ⊥ ∧ IsCoprime I m
  · by_cases left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m
    · rw [dite_eq_left (ideal_coprime_mul hI left_kernel_of_one_minus_eps), dite_eq_left hI, dite_eq_left left_kernel_of_one_minus_eps, mk_mul_homomorphism hI left_kernel_of_one_minus_eps, map_mul,
        Units.val_mul]
    · rw [dite_eq_left hI, dite_eq_right left_kernel_of_one_minus_eps, mul_zero, dite_eq_right]
      rintro ⟨h0, hc⟩
      apply left_kernel_of_one_minus_eps
      refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).2⟩
      rintro rfl
      exact h0 (by rw [Ideal.mul_bot])
  · rw [dite_eq_right hI, zero_mul, dite_eq_right]
    rintro ⟨h0, hc⟩
    apply hI
    refine ⟨?_, (IsCoprime.mul_left_iff.mp hc).1⟩
    rintro rfl
    exact h0 (by rw [Ideal.bot_mul])

theorem ideal_char_bounded_by_one [Finite (coprime_ideal_quotient_type K M m)] (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (I : Ideal (𝓞 K)) :
    ‖ideal_character_value χ I‖ ≤ 1 := by
  have := coprime_ideal_quotient_cancel_mul K M m
  unfold ideal_character_value
  split_ifs with h
  · exact (character_values_have_unit_norm _ _).le
  · rw [norm_zero]
    exact zero_le_one

theorem ideal_char_zero_iff_not_coprime (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ideal_character_value χ I = 0 ↔ ¬ IsCoprime I m := by
  unfold ideal_character_value
  constructor
  · intro h hc
    rw [dite_eq_left ⟨hI, hc⟩] at h
    exact Units.ne_zero _ h
  · intro hc
    rw [dite_eq_right]
    rintro ⟨_, h⟩
    exact hc h

theorem principal_ideal_char_product_formula (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    ideal_character_value χ (Ideal.span {a}) = ∏ v ∈ real_places_of_character χ, sign_as_complex (embedding_of_isReal v.2 (a : K)) := by
  unfold ideal_character_value real_places_of_character
  rw [dite_eq_left (span_coprime_of_congruent_one ha h1)]
  exact (hecke_char_product_formula χ).choose_spec a ha h1

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
