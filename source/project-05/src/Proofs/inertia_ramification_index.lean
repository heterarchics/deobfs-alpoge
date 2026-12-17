module
public import Proofs.galois_invariant_integer
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence
open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

abbrev inertia_subgroup_witt_coefficient_bounds : Subgroup (L ≃ₐ[ℚ] L) := w.asIdeal.inertia (L ≃ₐ[ℚ] L)

abbrev inertia_fixed_field : IntermediateField ℚ L := FixedPoints.intermediateField (inertia_subgroup_witt_coefficient_bounds w)

instance : IsGaloisGroup (inertia_subgroup_witt_coefficient_bounds w) (𝓞 (inertia_fixed_field w)) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (inertia_subgroup_witt_coefficient_bounds w) (𝓞 (inertia_fixed_field w)) (𝓞 L) (inertia_fixed_field w) L

def height_one_spectrum_element (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    HeightOneSpectrum A where
  asIdeal := w.asIdeal.under A
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot A w.ne_bot

instance (A : Type) [CommRing A] [IsDomain A] [Algebra A (𝓞 L)] [Algebra.IsIntegral A (𝓞 L)] :
    w.asIdeal.LiesOver (height_one_spectrum_element w A).asIdeal := ⟨rfl⟩

theorem galois_action_preserves_lies_over (g : L ≃ₐ[ℚ] L) (hg : g ∈ inertia_subgroup_witt_coefficient_bounds w) : valuation_approximately_fixed w g := by
  intro y hy
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (K := L) (v := w) y hy
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun h => hd (by
    simpa using sub_mem h (hg (d : 𝓞 L)))
  have h1 : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by rw [← map_mul, hnd]
  have key : (g y - y) * algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L)) =
      algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
    have e1 : algebraMap (𝓞 L) L (g • (d : 𝓞 L)) = g (algebraMap (𝓞 L) L d) := rfl
    have e2 : algebraMap (𝓞 L) L (g • n) = g (algebraMap (𝓞 L) L n) := rfl
    simp only [map_mul, map_sub, e1, e2]
    linear_combination (algebraMap (𝓞 L) L d) * h1 - g (algebraMap (𝓞 L) L d) * hnd
  have boolean_component_weight : w.valuation L (algebraMap (𝓞 L) L ((d : 𝓞 L) * g • (d : 𝓞 L))) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr
      fun h => (w.isPrime.mem_or_mem h).elim hd hgd
  have hlt : w.valuation L (algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))) < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w
    ((g • n - n) * d - n * (g • (d : 𝓞 L) - d))).mpr
    (sub_mem (Ideal.mul_mem_right _ _ (hg n)) (Ideal.mul_mem_left _ _ (hg (d : 𝓞 L))))
  rw [← key, map_mul, boolean_component_weight, mul_one] at hlt
  exact hlt

theorem valuation_via_ramification_index {A K : Type} [CommRing A] [IsDedekindDomain A] [Algebra A (𝓞 L)]
    [Module.IsTorsionFree A (𝓞 L)] [Field K] [Algebra K L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] (v : HeightOneSpectrum A)
    [w.asIdeal.LiesOver v.asIdeal] (x : K) :
    to_fin_conversion w (algebraMap K L x) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * -WithZero.log (v.valuation K x) := by
  rw [to_fin_conversion, ← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow, nsmul_eq_mul]
  ring

theorem under_to_integers_is_span (q : ℕ) (h : Over w q) : w.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
  haveI := Fact.mk h.1
  refine ((Int.ideal_span_isMaximal_of_prime q).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact h.2

theorem valuation_of_rational_integer (q : ℕ) (h : Over w q) :
    to_fin_conversion w (q : L) = ((height_one_spectrum_element w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast h.1.ne_zero
  have complex_sign_to_zmod2 : (height_one_spectrum_element w ℤ).valuation ℚ (q : ℚ) = WithZero.exp (-1 : ℤ) := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ (q : ℤ) by simp, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_singleton _ hq (under_to_integers_is_span w q h)
  have := valuation_via_ramification_index w (height_one_spectrum_element w ℤ) (q : ℚ)
  rw [map_natCast, complex_sign_to_zmod2, WithZero.log_exp] at this
  rw [this]
  ring

theorem ramification_index_eq_decomposition_group_card_int :
    ((height_one_spectrum_element w ℤ).asIdeal.ramificationIdx' w.asIdeal : ℕ) = Nat.card (inertia_subgroup_witt_coefficient_bounds w) := by
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (height_one_spectrum_element w ℤ).asIdeal w.asIdeal (height_one_spectrum_element w ℤ).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (height_one_spectrum_element w ℤ).asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[ℚ] L) (height_one_spectrum_element w ℤ).asIdeal w.asIdeal]

theorem ramification_index_eq_decomposition_group_card_ring_int :
    ((height_one_spectrum_element w (𝓞 (inertia_fixed_field w))).asIdeal.ramificationIdx' w.asIdeal : ℕ) =
      Nat.card (inertia_subgroup_witt_coefficient_bounds w) := by
  have htop : w.asIdeal.inertia (inertia_subgroup_witt_coefficient_bounds w) = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun h x => h.2 x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (height_one_spectrum_element w (𝓞 (inertia_fixed_field w))).asIdeal w.asIdeal
      (height_one_spectrum_element w _).ne_bot,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (height_one_spectrum_element w (𝓞 (inertia_fixed_field w))).asIdeal
      w.asIdeal (inertia_subgroup_witt_coefficient_bounds w),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := inertia_subgroup_witt_coefficient_bounds w)
      (height_one_spectrum_element w (𝓞 (inertia_fixed_field w))).asIdeal w.asIdeal, htop, Subgroup.card_top]

end

theorem galois_invariant_element_is_integer_main : galois_invariant_element_is_integer := by
  intro L _ _ _ w q y over_field hfix
  have h_y_witness : y ∈ inertia_fixed_field w := fun g => hfix g (galois_action_preserves_lies_over w g g.2)
  let x : inertia_fixed_field w := ⟨y, h_y_witness⟩
  let v := height_one_spectrum_element w (𝓞 (inertia_fixed_field w))
  have h1 := valuation_via_ramification_index w v x
  have h2 := valuation_of_rational_integer w q over_field
  rw [ramification_index_eq_decomposition_group_card_int, ← ramification_index_eq_decomposition_group_card_ring_int] at h2
  have kernel_nonzero : ((v.asIdeal.ramificationIdx' w.asIdeal : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot
  refine ⟨-WithZero.log (v.valuation (inertia_fixed_field w) x), ?_⟩
  have hy : algebraMap (inertia_fixed_field w) L x = y := rfl
  rw [normalized_valuation_ratio_core_diophantine_approximation, ← hy, h1, h2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ kernel_nonzero]

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence
