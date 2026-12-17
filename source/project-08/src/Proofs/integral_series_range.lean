module

public import Proofs.formal_group_inverse

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def integral_power_series_to_laurent :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma bounded_coefficients_in_range (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (integral_power_series_to_laurent w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [integral_power_series_to_laurent, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma range_implies_bounded_coefficients {f : LaurentSeries K}
    (hf : f ∈ (integral_power_series_to_laurent w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma unit_maps_into_range {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (integral_power_series_to_laurent w g)⁻¹ ∈ (integral_power_series_to_laurent w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma is_unit_of_six (reduction_coordinate_height_dichotomy : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, reduction_coordinate_height_dichotomy] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma delta_inverse_in_range (j₀ : ℤ) (reduction_coordinate_height_dichotomy : w.valuation K (6 : K) = 1) :
    (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (integral_power_series_to_laurent w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = integral_power_series_to_laurent w X := by
    simp [integral_power_series_to_laurent, HahnSeries.ofPowerSeries_X]
  have hc := is_unit_of_six w reduction_coordinate_height_dichotomy
  by_cases hj : j₀ = 1728
  · have hΔ : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        integral_power_series_to_laurent w (1259712 * (1 - X ^ 2)) := by
      simp only [weierstrass_curve_j0_t, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine unit_maps_into_range w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        integral_power_series_to_laurent w (1259712 * (X ^ 3 - 1)) := by
      simp only [weierstrass_curve_j0_t, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine unit_maps_into_range w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma coefficients_in_range (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (integral_power_series_to_laurent w).range ∧
    (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (integral_power_series_to_laurent w).range ∧
    (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (integral_power_series_to_laurent w).range ∧
    (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (integral_power_series_to_laurent w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (integral_power_series_to_laurent w).range :=
    ⟨X, by simp [integral_power_series_to_laurent, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (integral_power_series_to_laurent w).range := by
    unfold weierstrass_curve_j0_t; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (integral_power_series_to_laurent w).range := by
    unfold weierstrass_curve_j0_t; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold weierstrass_curve_j0_t; split_ifs <;> rfl
  have h₂ : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold weierstrass_curve_j0_t; split_ifs <;> rfl
  have h₃ : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold weierstrass_curve_j0_t; split_ifs <;> rfl
  have hb₂ :
      (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (integral_power_series_to_laurent w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have h_4 :
      (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (integral_power_series_to_laurent w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have coefficients_integral :
      (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (integral_power_series_to_laurent w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, h_4, coefficients_integral⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) h_4)

end Integral

theorem integrality_of_p_division_polynomial_valuation_height_bounds_5_2 : integrality_of_p_division_polynomial_valuation_height_bounds_5_3 := by
  classical
  intro K _ _ w j₀ p T _ _ reduction_coordinate_height_dichotomy hx
  have h_delta_inverse := delta_inverse_in_range w j₀ reduction_coordinate_height_dichotomy
  obtain ⟨hc₄, hb₂, h_4, coefficients_integral⟩ := coefficients_in_range w j₀
  generalize weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (integral_power_series_to_laurent w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact bounded_coefficients_in_range w y hyw
  apply range_implies_bounded_coefficients
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (integral_power_series_to_laurent w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) h_4
  have hP : ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0) ∈ (integral_power_series_to_laurent w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold weierstrass_cubic_polynomial
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) h_4) this)) coefficients_integral
  rw [modified_c4_invariant, division_polynomial_product, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem h_delta_inverse _))) h_delta_inverse

end valuation_height_bounds_4
