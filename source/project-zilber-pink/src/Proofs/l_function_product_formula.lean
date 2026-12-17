import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.artin_l_function_characters
import Proofs.dirichlet_l_dedekind_zeta
import Proofs.real_place_character
import Proofs.dedekind_zeta_factorization
import Proofs.hecke_l_function_gamma

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem l_function_product_formula (hFE : dedekind_functional_equation) (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (spectrum_map_composition : F 1 = fun s =>
      spectrum_fiber_properties.dedekind_zeta_function hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (choose_artin_l_function hr ψ).GammaFactors s * (choose_artin_l_function hr ψ).LSeries_2 s)
    (s : ℂ) : ∏ ψ ∈ all_characters_finset K L, F ψ s = spectrum_fiber_properties.dedekind_zeta_function hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have l_pos : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have house_pow_le_pow_house : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ all_characters_finset K L, F ψ z = spectrum_fiber_properties.dedekind_zeta_function hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ all_characters_finset K L := by simp [all_characters_finset]
    have h_prod_bound : ∏ ψ ∈ (all_characters_finset K L).erase 1, F ψ z = ∏ ψ ∈ (all_characters_finset K L).erase 1,
        (choose_artin_l_function hr ψ).GammaFactors z * (choose_artin_l_function hr ψ).LSeries_2 z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have house_one_le_one_house_function_and_theta_polynomials : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((choose_artin_l_function (K := K) (L := L) hr 1).GammaFactors z *
          (choose_artin_l_function (K := K) (L := L) hr 1).LSeries_2 z) := by
      rw [spectrum_map_composition]
      simp only
      rw [spectrum_fiber_properties.dedekind_zeta_completed_form hFE K hz, dirichlet_L_trivial_equals_dedekind_zeta hr hz, HeckeCharacter.GammaFactors,
        trivial_char_support_empty hr, ← house_pow_le_pow_house z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, h_prod_bound, house_one_le_one_house_function_and_theta_polynomials, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (choose_artin_l_function hr ψ).GammaFactors z * (choose_artin_l_function hr ψ).LSeries_2 z) h1,
      Finset.prod_mul_distrib, abelian_L_function_gamma_product hr hab z, ← dedekind_zeta_factorization hr hab hz,
      spectrum_fiber_properties.dedekind_zeta_completed_form hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [spectrum_map_composition]
      refine (spectrum_fiber_properties.dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_2 hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero l_pos hK0)
    · exact (hF ψ h).1
  have h_theta_5 : Differentiable ℂ (fun z => ∏ ψ ∈ all_characters_finset K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have h_has_fderiv_3 := spectrum_fiber_properties.dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_2 hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ all_characters_finset K L, F ψ z) =ᶠ[nhds (2 : ℂ)] spectrum_fiber_properties.dedekind_zeta_function hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => h_theta_5.analyticAt z) (fun z _ => h_has_fderiv_3.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end artin_l_function_frobenius
end invariant_function_structure
