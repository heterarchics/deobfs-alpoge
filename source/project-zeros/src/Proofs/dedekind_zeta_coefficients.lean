import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

private lemma coeff_sum_over_ideals (c : HeckeCharacter K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold HeckeCharacter.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma poincare_card_equality (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem zeta_coeff_is_ideal_count (n : ℕ) :
    (stab_one K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeff_sum_over_ideals, poincare_card_equality]
  simp [HeckeCharacter.stab_one]

theorem dirichlet_series_eq_dedekind_zeta (s : ℂ) : (stab_one K).LSeries_2 s = dedekindZeta K s := by
  simp only [HeckeCharacter.LSeries_2, dedekindZeta]
  congr 1
  funext n
  exact zeta_coeff_is_ideal_count n

theorem gamma_factor_of_dedekind_zeta (s : ℂ) :
    (stab_one K).GammaFactors s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [HeckeCharacter.GammaFactors, HeckeCharacter.stab_one]

theorem hecke_character_first_coefficient_is_one : (stab_one K).is_trivial := fun _ _ _ => rfl

theorem coeff_norm_bound_by_ideal_count (c : HeckeCharacter K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [coeff_sum_over_ideals, poincare_card_equality]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem coeff_one_eq_one (c : HeckeCharacter K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end HeckeCharacter

end invariant_function_structure
