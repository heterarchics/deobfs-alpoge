import Proofs.schneider_transcendence_height
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open bounded_height_framework_2.V PowerSeries

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_restriction_and_hensel_lifting

variable {K E : Type} [Field K] [Field E]

private def subring_from_constant_coefficient (z : pointed_stalk_hom K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def ring_hom_from_constant_coefficient (z : pointed_stalk_hom K E) : subring_from_constant_coefficient z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def valuation_on_laurent_series (z : pointed_stalk_hom K E) : pointed_stalk_hom (LaurentSeries K) E :=
  ⟨subring_from_constant_coefficient z, ring_hom_from_constant_coefficient z⟩

private theorem valuation_compatible_with_constant_coeff (z : pointed_stalk_hom K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (valuation_on_laurent_series z).A ∧
      (valuation_on_laurent_series z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (valuation_on_laurent_series z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [pointed_stalk_hom.val, hmem, hp, ↓reduceDIte]
  change ring_hom_from_constant_coefficient z ⟨_, hmem⟩ = _
  simp only [ring_hom_from_constant_coefficient, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties (z : pointed_stalk_hom K E) : z.val 0 = 0 := by
  simp only [pointed_stalk_hom.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem inverse_power_series_as_laurent_series (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem valuation_unit_or_inverse (z : pointed_stalk_hom K E) (hz : dual_place_compatibility z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (valuation_on_laurent_series z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (valuation_on_laurent_series z).A ∧
        (valuation_on_laurent_series z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (valuation_compatible_with_constant_coeff z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [inverse_power_series_as_laurent_series p hc]
  refine ⟨(valuation_compatible_with_constant_coeff z _ hinv).1, ?_⟩
  rw [(valuation_compatible_with_constant_coeff z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem exists_lifting_valuation_to_laurent (z : pointed_stalk_hom K E) (hz : dual_place_compatibility z) :
    ∃ z' : pointed_stalk_hom (LaurentSeries K) E, dual_place_compatibility z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨valuation_on_laurent_series z, fun x => ?_, fun p hp => valuation_compatible_with_constant_coeff z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact valuation_unit_or_inverse z hz p
  by_cases zero_character_bounded_denominator : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [zero_character_bounded_denominator]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(valuation_compatible_with_constant_coeff z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (valuation_compatible_with_constant_coeff z q hmem).2, zero_character_bounded_denominator, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact inverse_power_series_as_laurent_series q zero_character_bounded_denominator
    rw [hx]
    exact valuation_unit_or_inverse z hz _

end bounded_height_framework_2.schneider_transcendence_height.valuation_restriction_and_hensel_lifting
