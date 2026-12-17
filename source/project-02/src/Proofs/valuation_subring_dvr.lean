import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace valuation_subring_dvr

theorem valuation_subring_membership_valuation_subring_dvr {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (x : 𝓞 F) :
    (x : F) ∈ O := by
  have h : IsIntegral O (x : F) := (RingOfIntegers.isIntegral_coe x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

def tocomputable_with_exp_bound {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) : 𝓞 F →+* O where
  toFun x := ⟨x, valuation_subring_membership_valuation_subring_dvr O x⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem inverse_in_R {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (s : 𝓞 F)
    (hs : tocomputable_with_exp_bound O s ∉ IsLocalRing.maximalIdeal O) : (s : F)⁻¹ ∈ O := by
  have hu : IsUnit (tocomputable_with_exp_bound O s) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  obtain ⟨u, hu⟩ := hu
  have h1 : (s : F) * (((u⁻¹ : Oˣ) : O) : F) = 1 := by
    have h2 := congrArg (fun z : O => (z : F)) u.mul_inv
    simp only [hu] at h2
    simpa [tocomputable_with_exp_bound] using h2
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Oˣ) : O).2

open IsDedekindDomain in
theorem h_vanishes_on_U (F : Type) [Field F] [NumberField F] (O : ValuationSubring F) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have hpb : (IsLocalRing.maximalIdeal O).comap (tocomputable_with_exp_bound O) ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    have hb' : tocomputable_with_exp_bound O b ∉ IsLocalRing.maximalIdeal O := by
      intro h
      have hmem : b ∈ (IsLocalRing.maximalIdeal O).comap (tocomputable_with_exp_bound O) := h
      rw [hbot, Ideal.mem_bot] at hmem
      exact nonZeroDivisors.ne_zero hb hmem
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (valuation_subring_membership_valuation_subring_dvr O a) (inverse_in_R O b hb')
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨(IsLocalRing.maximalIdeal O).comap (tocomputable_with_exp_bound O), inferInstance, hpb⟩
  have hle : HeightOneSpectrum.valuationSubringAtPrime F v ≤ O := by
    rintro x ⟨a, s, hs, rfl⟩
    exact O.mul_mem _ _ (valuation_subring_membership_valuation_subring_dvr O a) (inverse_in_R O s hs)
  have q_exists := ValuationSubring.eq_of_le_of_ne_top _ hle hO
  have key : IsDiscreteValuationRing (HeightOneSpectrum.valuationSubringAtPrime F v) ∧
      Finite (IsLocalRing.ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)) := by
    have := v.isMaximal
    have : IsLocalization.AtPrime (HeightOneSpectrum.valuationSubringAtPrime F v) v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField F v.asIdeal.primeCompl _
    refine ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v.ne_bot _, ?_⟩
    exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toEquiv
  rw [← q_exists]
  exact key

end valuation_subring_dvr

theorem valuation_subring_dvr : scheme_valuation_factorization_proposition := by
  intro F _ _ O hO
  exact valuation_subring_dvr.h_vanishes_on_U F O hO

end bounded_height_framework.scheme_height_bounds.Scheme
