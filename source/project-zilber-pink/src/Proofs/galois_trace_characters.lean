import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm
import Proofs.artin_l_function_characters
import Proofs.frobenius_inertia_quotient
import Proofs.inertia_degree_norm

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem trace_as_sum_of_characters (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (n : ℕ) :
    (spectrum_fiber_properties.ideal_power_sum_real L n : ℂ) = ∑ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).ideal_power_sum_complex n := by
  classical
  have hT := spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n
  have hsupp : ∀ {M : Type} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M),
      (∀ v k, 1 ≤ k → n < Ideal.absNorm v.asIdeal → f v k = 0) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ hT.toFinset := by
    intro M _ f hf v boolean_component_weight
    have hle : Ideal.absNorm v.asIdeal ≤ n := by
      by_contra hle
      exact boolean_component_weight (Finset.sum_eq_zero fun k hk => hf v k (Finset.mem_Icc.1 hk).1 (not_le.1 hle))
    simpa using hle
  have house_pow_le_pow_house : ∀ (v : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k → n < Ideal.absNorm v.asIdeal →
      Ideal.absNorm v.asIdeal ^ k ≠ n := fun v k hk h =>
    (lt_of_lt_of_le h (Nat.le_self_pow (by omega) _)).ne'
  rw [explicit_sum_formula_for_counting_function (K := K) (L := L) n,
    finsum_eq_sum_of_support_subset _ (hsupp (fun v j =>
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)
      fun v k hk h => by simp [house_pow_le_pow_house v k hk h])]
  unfold HeckeCharacter.ideal_power_sum_complex
  rw [Finset.sum_congr rfl fun ψ _ => finsum_eq_sum_of_support_subset _ (hsupp (fun v k =>
      if Ideal.absNorm v.asIdeal ^ k = n then
        (choose_artin_l_function hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
      fun v k hk h => by simp [house_pow_le_pow_house v k hk h])]
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [h, true_and, ↓reduceIte]
    rw [← Finset.sum_mul, frobenius_sum_formula hr hab v (Finset.mem_Icc.1 hk).1]
    split_ifs <;> simp
  · simp [h]

end

end artin_l_function_frobenius
end invariant_function_structure
