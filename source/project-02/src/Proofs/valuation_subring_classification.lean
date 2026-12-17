import Proofs.hermite_norm_curve_props

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open NumberField

namespace valuation_ring_finite_place

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem local_integrality_iff (v : FinitePlace E) (a : E) : a ∈ bounded_degree_set v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem valuation_ring_proper (v : FinitePlace E) : bounded_degree_set v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have kernel_nonzero : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ bounded_degree_set v := by rw [h]; trivial
  rw [local_integrality_iff, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr kernel_nonzero)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem coe_mem_valuation_subring (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have frame_derivative_formula := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (frame_derivative_formula.mem_of_integral hi)

theorem inverse_in_R (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem valuation_subring_is_finite_place (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, bounded_degree_set v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => coe_mem_valuation_subring O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have number_field_height_bound_main : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have h_poly_eval : b ∈ P' := hm
      rw [hbot] at h_poly_eval
      exact corollary_Q ((Submodule.mem_bot _).mp h_poly_eval)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (coe_mem_valuation_subring O a) (inverse_in_R O (f b) number_field_height_bound_main)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : bounded_degree_set (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [bounded_degree_set, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have moller_character_formula : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have kernel_nonzero : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr moller_character_formula
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ kernel_nonzero]
  rw [hy']
  exact O.mul_mem _ _ (coe_mem_valuation_subring O n) (inverse_in_R O (f d) hd)

end valuation_ring_finite_place

theorem valuation_ring_finite_place : main_conjecture_alias_extended_scheme_height_properties := fun _ _ _ =>
  ⟨valuation_ring_finite_place.local_integrality_iff, fun O => ⟨valuation_ring_finite_place.valuation_subring_is_finite_place O, fun ⟨v, frame_derivative_formula⟩ => frame_derivative_formula ▸ valuation_ring_finite_place.valuation_ring_proper v⟩⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
