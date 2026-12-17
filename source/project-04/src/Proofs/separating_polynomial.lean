import Proofs.vanishing_order_bump_functions
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.Core

private def separating_polynomial_def {n : ℕ} (ξ η : main_multivariable_approximation.complex_vector_main_multivariable_approximation n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma eval_of_difference_nonzero {n : ℕ} (ξ η : main_multivariable_approximation.complex_vector_main_multivariable_approximation n) : eval ξ (separating_polynomial_def ξ η) ≠ 0 := by
  unfold separating_polynomial_def
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma eval_of_difference_vanishes {n : ℕ} {ξ η : main_multivariable_approximation.complex_vector_main_multivariable_approximation n} (kernel_nonzero : η ≠ ξ) :
    eval η (separating_polynomial_def ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp kernel_nonzero
  simp [separating_polynomial_def, h]

theorem core_intermediate_to_conclusion_main : core_intermediate_to_conclusion := by
  intro h_valuation_norm n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, h_zero_locus_prop, h_deformation⟩ := h_valuation_norm n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, separating_polynomial_def ξ η with hs
  have h_aeval_ne_zero_10 : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => eval_of_difference_nonzero ξ η
  have eval_ne_zero_4 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have delta_bound_hypothesis : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases h_eval_ne_zero_12 : eval ζ U.Δ = 0
    · simp [h_eval_ne_zero_12]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [h_zero_locus_prop]
      exact ⟨h_eval_ne_zero_12, hζ⟩
    by_cases h_zeta_decomp : ζ = ξ
    · simp [h_zeta_decomp]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (eval_of_difference_vanishes h_zeta_decomp)
    simp [this]
  choose m hm using fun k => (delta_bound_hypothesis k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero eval_ne_zero_4 h_aeval_ne_zero_10)
  · have h_mem_iff_mul_eq_zero : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := h_deformation _ h_mem_iff_mul_eq_zero
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end bounded_height_framework.height_bound_conjectures_2.Core
