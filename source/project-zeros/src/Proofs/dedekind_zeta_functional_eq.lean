import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

noncomputable def ideal_power_sum_complex (c : HeckeCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def stab_one : HeckeCharacter K where
  toFun _ := 1
  modulus := ⊤
  real_infinite_places := ∅
  modulus_ne_bot := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end HeckeCharacter

namespace spectrum_fiber_properties

noncomputable def ideal_power_sum_real (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def dedekind_zeta_function (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : dedekind_functional_equation) (K : Type) [Field K] [NumberField K]

theorem dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_2 : Differentiable ℂ (dedekind_zeta_function hFE K) :=
  (hFE K).choose_spec.1

theorem dedekind_zeta_functional_equation_dedekind_zeta_ideal_counts (s : ℂ) : dedekind_zeta_function hFE K (1 - s) = dedekind_zeta_function hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem dedekind_zeta_completed_form {s : ℂ} (hs : 1 < s.re) : dedekind_zeta_function hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end spectrum_fiber_properties

end invariant_function_structure
