import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function

namespace invariant_function_structure

namespace artin_l_frobenius

namespace galois_character_descend

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem Hecke_character_construction (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_deformation : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      L_function_partial_product K M χ (Ideal.span {a}) =
        ∏ v ∈ complex_places_filter K M, sign_as_complex (embedding_of_isReal v.2 (a : K))) :
    ∃ c : HeckeCharacter K, c.modulus = m ∧ c.real_infinite_places = complex_places_filter K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then L_function_partial_product K M χ I else 0 := by
  classical
  have complex_sign_to_zmod2 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → L_function_partial_product K M χ I ≠ 0 := by
    intro I _ _ h
    have := unit_norm_of_artin_character (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then L_function_partial_product K M χ I else 0
    modulus := m
    real_infinite_places := complex_places_filter K M
    modulus_ne_bot := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact artin_l_trivial_ideal χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases left_kernel_of_one_minus_eps : J = ⊥
    · subst left_kernel_of_one_minus_eps; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact left_kernel_of_one_minus_eps h
    by_cases h_is_integral_20 : IsCoprime I m
    · by_cases h_extra_7 : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left h_is_integral_20 h_extra_7
        simp only [ne_eq, hI, left_kernel_of_one_minus_eps, hIJ, not_false_eq_true, h_is_integral_20, h_extra_7, hc, and_self, ite_true]
        exact artin_l_multiplicative χ hI left_kernel_of_one_minus_eps
      · have hc : ¬ IsCoprime (I * J) m := fun h => h_extra_7 (IsCoprime.of_mul_left_right h)
        simp [left_kernel_of_one_minus_eps, h_extra_7, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => h_is_integral_20 (IsCoprime.of_mul_left_left h)
      simp [hI, h_is_integral_20, hc]
  · intro I
    split_ifs
    · exact (unit_norm_of_artin_character χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact complex_sign_to_zmod2 I hI hc
    · simp [hI, hc]
  · intro a ha ham
    have hI : Ideal.span {a} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
    have hc : IsCoprime (Ideal.span {a}) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      rw [Ideal.eq_top_iff_one]
      have h1 : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      have h2 : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right ham
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true]
    exact h_deformation a ha ham

end

end galois_character_descend

end artin_l_frobenius

end invariant_function_structure
