import Mathlib
import Proofs.hecke_character_lseries
import Proofs.character_sum_ideal_power
import Proofs.dedekind_zeta_functional_eq

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
theorem dedekind_zeta_function_explicit_formula (hm : m ≠ ⊥) [Finite (coprime_ideal_quotient_type K M m)] (n : ℕ) :
    ∑ᶠ χ : coprime_ideal_quotient_type K M m →* ℂˣ, (def_char_from_hom hm χ).ideal_power_sum_complex n =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
            equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (coprime_ideal_quotient_type K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  have : IsCancelMul (coprime_ideal_quotient_type K M m) := coprime_ideal_quotient_cancel_mul K M m
  have : Finite (coprime_ideal_quotient_type K M m →* ℂˣ) := characters_finite
  let : Fintype (coprime_ideal_quotient_type K M m →* ℂˣ) := Fintype.ofFinite _
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  set S := hfin.toFinset with hS
  have hsupp : ∀ (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v k, f v k ≠ 0 → Ideal.absNorm v.asIdeal ^ k = n) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ (S : Set _) := by
    intro f hf v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    obtain ⟨k, hk, kernel_nonzero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
    have from_membership : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq := hf v k kernel_nonzero_2
    rw [hS, Set.Finite.coe_toFinset]
    show Ideal.absNorm v.asIdeal ≤ n
    rw [← heq]
    exact Nat.le_self_pow (by omega) _
  have hL : ∀ χ : coprime_ideal_quotient_type K M m →* ℂˣ, (def_char_from_hom hm χ).ideal_power_sum_complex n =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (def_char_from_hom hm χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
          else 0 := by
    intro χ
    unfold HeckeCharacter.ideal_power_sum_complex
    exact finsum_eq_sum_of_support_subset _
      (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))
  rw [finsum_eq_sum_of_support_subset _
    (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun χ _ => hL χ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have from_membership : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h_trace_zero := sum_characters_ideal_power (M := M) hm v k from_membership
  rw [finsum_eq_sum_of_fintype] at h_trace_zero
  by_cases hA : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [hA, ↓reduceIte, true_and]
    rw [← Finset.sum_mul, h_trace_zero]
    split_ifs <;> simp
  · simp [hA]

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
