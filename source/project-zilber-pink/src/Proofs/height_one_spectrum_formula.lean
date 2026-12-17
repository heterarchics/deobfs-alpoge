import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.height_one_spectrum_norm
import Proofs.artin_l_function_characters
import Proofs.inertia_galois_sum

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem explicit_formula_height_one_spectrum (hr : Artin_from_Hecke) (σ : Gal(L/K)) (n : ℕ) :
    fourier_coefficient_sum hr σ n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k else 0 := by
  classical
  set S := (spectrum_fiber_properties.finite_height_one_spectrum_bounded_norm (K := K) n).toFinset with hS
  have key : ∀ g : HeightOneSpectrum (𝓞 K) → ℕ → ℂ,
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0) =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0 := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    obtain ⟨k, hk, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero boolean_component_weight
    have main_result_q_submodule_and_formal_series : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact kernel_nonzero (by simp [h])
    have from_membership : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [hS, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← main_result_q_submodule_and_formal_series]
    exact Nat.le_self_pow from_membership _
  have e1 : ∀ ψ ∈ all_characters_finset K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (choose_artin_l_function hr ψ).ideal_power_sum_complex n =
      (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then
          (choose_artin_l_function hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
        else 0 := by
    intro ψ _
    congr 1
    have h := key (fun v k ↦
      (choose_artin_l_function hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
    beta_reduce at h
    exact h
  have e2 := key (fun v k ↦ (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * inertia_galois_sum hr σ v k)
  beta_reduce at e2
  rw [e2]
  unfold fourier_coefficient_sum
  rw [Finset.sum_congr rfl e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · simp only [inertia_galois_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  · simp

end

end artin_l_function_frobenius
end invariant_function_structure
