module
public import Proofs.p_adic_j_invariant_approx
public import Proofs.hensel_lemma
public import Proofs.power_series_truncation_eval

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem monomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_j0_t j₀ t).map f = weierstrass_curve_j0_t j₀ (f t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem prePsi_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((weierstrass_curve_j0_t j₀ t).preΨ n).map f = (weierstrass_curve_j0_t j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, monomial_map_commutes]

private def delta_factor {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def delta_exponent (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem delta_factor_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (delta_factor j₀ t) = delta_factor j₀ (f t) := by
  unfold delta_factor
  split_ifs <;> simp

private theorem discriminant_formula_valuation_height_bounds_5_3 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (weierstrass_curve_j0_t j₀ t).Δ = 1259712 * delta_factor j₀ t := by
  unfold weierstrass_curve_j0_t delta_factor
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem c4_formula_valuation_height_bounds_5_3 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (weierstrass_curve_j0_t j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem j_invariant_expansion_special {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : delta_factor j₀ t ≠ 0) (hΔ : (weierstrass_curve_j0_t j₀ t).Δ ≠ 0) :
    j_invariant_variant (weierstrass_curve_j0_t j₀ t) - j₀ = 1728 * t ^ delta_exponent j₀ / delta_factor j₀ t := by
  rw [j_invariant_variant, div_sub' hΔ, div_eq_div_iff hΔ hd, discriminant_formula_valuation_height_bounds_5_3, c4_formula_valuation_height_bounds_5_3]
  rcases hj with rfl | rfl <;> simp [delta_exponent, delta_factor] <;> ring

private def division_polynomial_numerator {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (x k)) ^ 2

private theorem division_polynomial_numerator_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (division_polynomial_numerator W p x) = division_polynomial_numerator (W.map f) p (fun k => f (x k)) := by
  simp [division_polynomial_numerator, weierstrass_cubic_polynomial, map_sum, map_prod, map_ofNat]

private theorem division_polynomial_numerator_congr {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    division_polynomial_numerator W p x = division_polynomial_numerator W p y := by
  unfold division_polynomial_numerator
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem j_invariant_as_c4_cubed_over_delta {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    modified_c4_invariant W p T = division_polynomial_numerator W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold modified_c4_invariant division_polynomial_product division_polynomial_numerator
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem delta_factor_and_discriminant_are_units_in_power_series {R : Type} [CommRing R] (j₀ : ℤ) (reduction_coordinate_height_dichotomy : IsUnit (6 : R)) :
    IsUnit (delta_factor j₀ (X : R⟦X⟧)) ∧ IsUnit (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact reduction_coordinate_height_dichotomy : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact reduction_coordinate_height_dichotomy : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have h_val_nonneg : IsUnit (delta_factor j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, delta_factor_commutes_with_ring_hom, constantCoeff_X]
    unfold delta_factor
    split_ifs <;> simp
  exact ⟨h_val_nonneg, by rw [discriminant_formula_valuation_height_bounds_5_3]; exact (hc.map (PowerSeries.C (R := R))).mul h_val_nonneg⟩

private theorem valuation_lt_one_in_maximal_ideal {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring) (h : v a < 1) :
    a ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rintro ⟨u, rfl⟩
  have h1 : v ((u : v.valuationSubring) : L) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 := by
    have e : ((u : v.valuationSubring) : L) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 :=
      congrArg (fun x : v.valuationSubring => (x : L)) u.mul_inv
    rw [← map_mul, e, map_one]
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) ≤ 1 :=
    (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring)).2
  exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h2) h).ne

private theorem valuation_eq_one_is_unit {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def valuation_subring_to_laurent_series {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem valuation_subring_to_laurent_series_injective {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (valuation_subring_to_laurent_series A) := by
  intro a b h
  unfold valuation_subring_to_laurent_series at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem valuation_subring_to_laurent_series_maps_X {L : Type} [Field L] (A : ValuationSubring L) :
    valuation_subring_to_laurent_series A X = HahnSeries.single 1 1 := by
  simp [valuation_subring_to_laurent_series, HahnSeries.ofPowerSeries_X]

private theorem scalar_mult_nonzero_and_annihilated {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem divisibility_of_truncated_eval {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : division_polynomial_vanishing)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (p_ge_five : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (h_aeval_witt_jacobian : (weierstrass_curve_j0_t j₀ (t₀ : L)).Δ ≠ 0)
    (flat_section : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (power_series_divisibility_instances : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_support_finite_4 : addOrderOf power_series_divisibility_instances = p) (T : (weierstrass_curve_j0_t j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • power_series_divisibility_instances).xRep 0 = valuation_subring_to_laurent_series A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (homogeneous_poly_deriv_at_zero : IsUnit (((weierstrass_curve_j0_t j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨h_scalar_mult, h_scalar_annihilated⟩ := scalar_mult_nonzero_and_annihilated h_support_finite_4 hk hkp
  obtain ⟨h_length_bound_3, hpT⟩ := scalar_mult_nonzero_and_annihilated hT hk hkp
  set f := (weierstrass_curve_j0_t j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine hensel_truncation_divisibility f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, prePsi_map_commutes, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact homogeneous_poly_deriv_at_zero
  · apply valuation_subring_to_laurent_series_injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, prePsi_map_commutes]
    have hX : ((valuation_subring_to_laurent_series A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        valuation_subring_to_laurent_series_maps_X]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • power_series_divisibility_instances) p flat_section hodd hpf h_scalar_mult).mp h_scalar_annihilated
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, prePsi_map_commutes]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p h_aeval_witt_jacobian hodd (Nat.cast_ne_zero.mpr hp.ne_zero) h_length_bound_3).mp hpT

private theorem coeff_vanishing_modulus {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (reduction_coordinate_height_dichotomy : IsUnit (6 : A))
    (power_series_divisibility_instances : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • power_series_divisibility_instances).xRep 0 = valuation_subring_to_laurent_series A (ξ k))
    (derivative_extension_analytic : A⟦X⟧) (hDA : derivative_extension_analytic * delta_factor j₀ (X : A⟦X⟧) = 1728 * X ^ delta_exponent j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : modified_c4_invariant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p power_series_divisibility_instances - j₀ -
        Polynomial.aeval (j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < delta_exponent j₀ * μ, coeff i (division_polynomial_numerator (weierstrass_curve_j0_t j₀ (X : A⟦X⟧)) p ξ -
      (weierstrass_curve_j0_t j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C derivative_extension_analytic)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_val_nonneg, delta_le_a⟩ := delta_factor_and_discriminant_are_units_in_power_series j₀ reduction_coordinate_height_dichotomy
  obtain ⟨galois_orbit_finiteness_3, h_complexity_bound⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = weierstrass_curve_j0_t j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← h_complexity_bound]
  rw [← h_complexity_bound] at delta_le_a
  have map_eq_j0 : galois_orbit_finiteness_3.map (valuation_subring_to_laurent_series A) = weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [h_complexity_bound, monomial_map_commutes, valuation_subring_to_laurent_series_maps_X]
  have flat_section : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = valuation_subring_to_laurent_series A galois_orbit_finiteness_3.Δ := by
    rw [← WeierstrassCurve.map_Δ, map_eq_j0]
  have h_delta_ne_zero_2 : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [flat_section]; exact (map_ne_zero_iff _ (valuation_subring_to_laurent_series_injective A)).mpr delta_le_a.ne_zero
  have hsF : delta_factor j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      valuation_subring_to_laurent_series A (delta_factor j₀ (X : A⟦X⟧)) := by
    rw [delta_factor_commutes_with_ring_hom, valuation_subring_to_laurent_series_maps_X]
  have h_max_ideal_fg : delta_factor j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (valuation_subring_to_laurent_series_injective A)).mpr h_val_nonneg.ne_zero
  have h_fin_family : j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      valuation_subring_to_laurent_series A derivative_extension_analytic := by
    rw [j_invariant_expansion_special j₀ _ hj h_max_ideal_fg h_delta_ne_zero_2, div_eq_iff h_max_ideal_fg, hsF, ← map_mul, hDA, map_mul,
      map_pow, valuation_subring_to_laurent_series_maps_X, map_ofNat]
  have hQ : modified_c4_invariant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p power_series_divisibility_instances *
      (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        valuation_subring_to_laurent_series A (division_polynomial_numerator galois_orbit_finiteness_3 p ξ) := by
    rw [j_invariant_as_c4_cubed_over_delta _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_delta_ne_zero_2), division_polynomial_numerator_commutes_with_ring_hom,
      map_eq_j0]
    exact division_polynomial_numerator_congr _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (valuation_subring_to_laurent_series A derivative_extension_analytic) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      valuation_subring_to_laurent_series A ((trunc μ ψ).eval₂ PowerSeries.C derivative_extension_analytic) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [valuation_subring_to_laurent_series, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [h_fin_family, hE] at hg
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, hdU⟩ := h_val_nonneg
  have h_det_eq_one_2 : derivative_extension_analytic = 1728 * X ^ delta_exponent j₀ * ((entrywise_differentiability_quadratic_form_factorization⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((entrywise_differentiability_quadratic_form_factorization⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * galois_orbit_finiteness_3.Δ ^ p :=
    ⟨_, rfl⟩
  have h_derivative_galois_eq : derivative_extension_analytic ^ μ * galois_orbit_finiteness_3.Δ ^ p = X ^ (delta_exponent j₀ * μ) * V := by
    rw [hV, h_det_eq_one_2, pow_mul]; ring
  obtain ⟨B, b_def⟩ : ∃ B : A⟦X⟧, B = division_polynomial_numerator galois_orbit_finiteness_3 p ξ -
      galois_orbit_finiteness_3.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C derivative_extension_analytic) := ⟨_, rfl⟩
  rw [← b_def]
  have hB : valuation_subring_to_laurent_series A B = valuation_subring_to_laurent_series A (derivative_extension_analytic ^ μ * galois_orbit_finiteness_3.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [b_def, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← flat_section, map_mul, map_pow,
      map_pow, ← flat_section]
    linear_combination ((weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have is_unit_preserved_under_ring_map : PowerSeries.map (algebraMap A L) B =
      X ^ (delta_exponent j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [h_derivative_galois_eq] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (delta_exponent j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (delta_exponent j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, is_unit_preserved_under_ring_map⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem divisibility_from_coeff_vanishing {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (derivative_extension_analytic : R⟦X⟧) (hDA : derivative_extension_analytic * delta_factor j₀ (X : R⟦X⟧) = 1728 * X ^ delta_exponent j₀)
    (D₀ : R) (h_eventually_2 : D₀ * delta_factor j₀ t₀ = 1728 * t₀ ^ delta_exponent j₀)
    (hd₀ : IsUnit (delta_factor j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < delta_exponent j₀ * μ, coeff i (division_polynomial_numerator (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)) p ξ -
      (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C derivative_extension_analytic)) = 0) :
    t₀ ^ (delta_exponent j₀ * μ) ∣ division_polynomial_numerator (weierstrass_curve_j0_t j₀ t₀) p y -
      (weierstrass_curve_j0_t j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = delta_exponent j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, b_def⟩ : ∃ B, B = division_polynomial_numerator (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)) p ξ -
      (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C derivative_extension_analytic) :=
    ⟨_, rfl⟩
  rw [← b_def] at hB
  have hB0 : power_series_eval_mod_tn t₀ n B = 0 := by
    have pred_trace : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [power_series_eval_mod_tn_unfold, pred_trace, Polynomial.eval_zero, map_zero]
  have h_separation : (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)).map (power_series_eval_mod_tn t₀ n) =
      (weierstrass_curve_j0_t j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [monomial_map_commutes, monomial_map_commutes, power_series_eval_mod_tn_X]
  have h_truncation_eq : power_series_eval_mod_tn t₀ n (division_polynomial_numerator (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (division_polynomial_numerator (weierstrass_curve_j0_t j₀ t₀) p y) := by
    rw [division_polynomial_numerator_commutes_with_ring_hom, h_separation, division_polynomial_numerator_commutes_with_ring_hom]
    refine division_polynomial_numerator_congr _ _ fun k hk => ?_
    obtain ⟨from_membership, hkp⟩ := Finset.mem_Ico.mp hk
    rw [power_series_eval_mod_tn_unfold]
    exact dvd_implies_quotient_eq (dvd_sub_comm.mp (hy k from_membership hkp n))
  have hΔ : power_series_eval_mod_tn t₀ n (weierstrass_curve_j0_t j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (weierstrass_curve_j0_t j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, h_separation, WeierstrassCurve.map_Δ]
  have hden : power_series_eval_mod_tn t₀ n (delta_factor j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (delta_factor j₀ t₀) := by
    rw [delta_factor_commutes_with_ring_hom, delta_factor_commutes_with_ring_hom, power_series_eval_mod_tn_X]
  have quotient_eq : power_series_eval_mod_tn t₀ n derivative_extension_analytic = Ideal.Quotient.mk _ D₀ := by
    have h1 : power_series_eval_mod_tn t₀ n derivative_extension_analytic * power_series_eval_mod_tn t₀ n (delta_factor j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (delta_factor j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, h_eventually_2, map_mul, map_mul, map_pow, map_pow,
        power_series_eval_mod_tn_X, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (power_series_eval_mod_tn t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (power_series_eval_mod_tn_constant t₀ n)
  have homogeneous_form_eval_diophantine_approximation_main_2 : power_series_eval_mod_tn t₀ n ((trunc μ ψ).eval₂ PowerSeries.C derivative_extension_analytic) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, quotient_eq, hC, Polynomial.eval₂_at_apply]
  rw [b_def, map_sub, map_mul, map_pow, map_add, map_intCast, h_truncation_eq, hΔ, homogeneous_form_eval_diophantine_approximation_main_2] at hB0
  apply quotient_eq_implies_dvd
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem descent_divisibility_existence {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : division_polynomial_vanishing) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (p_ge_five : 5 ≤ p) (reduction_coordinate_height_dichotomy : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (power_series_divisibility_instances : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (h_support_finite_4 : addOrderOf power_series_divisibility_instances = p) (T : (weierstrass_curve_j0_t j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • power_series_divisibility_instances).xRep 0 = valuation_subring_to_laurent_series A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (homogeneous_poly_deriv_at_zero : ∀ k, 0 < k → k < p → IsUnit (((weierstrass_curve_j0_t j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : modified_c4_invariant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p power_series_divisibility_instances - j₀ -
        Polynomial.aeval (j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (weierstrass_curve_j0_t j₀ (t₀ : L)).Δ ^ p * (modified_c4_invariant (weierstrass_curve_j0_t j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (j_invariant_variant (weierstrass_curve_j0_t j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (delta_exponent j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨h_val_nonneg, delta_le_a⟩ := delta_factor_and_discriminant_are_units_in_power_series j₀ reduction_coordinate_height_dichotomy
  obtain ⟨entrywise_differentiability_quadratic_form_factorization, hdU⟩ := h_val_nonneg
  have hd₀ : IsUnit (delta_factor j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold delta_factor
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨decomp_witness, h_id_result⟩ := id hd₀
  obtain ⟨derivative_extension_analytic, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ delta_exponent j₀ * ((entrywise_differentiability_quadratic_form_factorization⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have h_deriv_eq : derivative_extension_analytic * delta_factor j₀ (X : A⟦X⟧) = 1728 * X ^ delta_exponent j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, h_eventually_2⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ delta_exponent j₀ * ((decomp_witness⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have h_delta_identity : D₀ * delta_factor j₀ t₀ = 1728 * t₀ ^ delta_exponent j₀ := by
    rw [h_eventually_2, ← h_id_result, mul_assoc, Units.inv_mul, mul_one]
  have hB := coeff_vanishing_modulus A j₀ hj p hp reduction_coordinate_height_dichotomy power_series_divisibility_instances ξ hξ derivative_extension_analytic h_deriv_eq ψ μ g hg
  have tower_degree_lower_bound : delta_factor j₀ (t₀ : L) = algebraMap A L (delta_factor j₀ t₀) :=
    (delta_factor_commutes_with_ring_hom (algebraMap A L) j₀ t₀).symm
  have h_eval_ne_zero : delta_factor j₀ (t₀ : L) ≠ 0 := by
    rw [tower_degree_lower_bound]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have h_aeval_witt_jacobian : (weierstrass_curve_j0_t j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [discriminant_formula_valuation_height_bounds_5_3]; exact mul_ne_zero (by norm_num) h_eval_ne_zero
  have h_delta_ne_zero_2 : (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← valuation_subring_to_laurent_series_maps_X, ← monomial_map_commutes, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (valuation_subring_to_laurent_series_injective A)).mpr delta_le_a.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => divisibility_of_truncated_eval A hDiv j₀ p hp p_ge_five t₀ ht₀ h_aeval_witt_jacobian h_delta_ne_zero_2 power_series_divisibility_instances h_support_finite_4 T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (homogeneous_poly_deriv_at_zero k hk hkp) n
  obtain ⟨c, hc'⟩ := divisibility_from_coeff_vanishing j₀ p t₀ ξ y hy' derivative_extension_analytic h_deriv_eq D₀ h_delta_identity hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have h_submodule_map := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, division_polynomial_numerator_commutes_with_ring_hom, monomial_map_commutes,
    ← WeierstrassCurve.map_Δ, monomial_map_commutes, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at h_submodule_map
  have h_tuple_eq : division_polynomial_numerator (weierstrass_curve_j0_t j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      modified_c4_invariant (weierstrass_curve_j0_t j₀ (t₀ : L)) p T * (weierstrass_curve_j0_t j₀ (t₀ : L)).Δ ^ p := by
    rw [j_invariant_as_c4_cubed_over_delta _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ h_aeval_witt_jacobian)]
    exact division_polynomial_numerator_congr _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have algebra_map_eq_j0 : algebraMap A L D₀ = j_invariant_variant (weierstrass_curve_j0_t j₀ (t₀ : L)) - j₀ := by
    rw [j_invariant_expansion_special j₀ _ hj h_eval_ne_zero h_aeval_witt_jacobian, eq_div_iff h_eval_ne_zero, tower_degree_lower_bound, ← map_mul, h_delta_identity, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← algebra_map_eq_j0]
  simp only [ValuationSubring.algebraMap_apply] at h_submodule_map h_tuple_eq ⊢
  linear_combination h_submodule_map - h_tuple_eq

private theorem product_eq_one_in_with_zero {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem valuation_of_natural_le_one_valuation_height_bounds_5 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuation_of_special_values_eq_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have reduction_coordinate_height_dichotomy := valuation_of_natural_le_one_valuation_height_bounds_5 w 6
  push_cast at reduction_coordinate_height_dichotomy
  have nonzero_weight_existence_main_implication_chains_2 := (product_eq_one_in_with_zero reduction_coordinate_height_dichotomy (valuation_of_natural_le_one_valuation_height_bounds_5 w p) (by rw [← map_mul, h])).1
  have h2 := valuation_of_natural_le_one_valuation_height_bounds_5 w 2
  have h3 := valuation_of_natural_le_one_valuation_height_bounds_5 w 3
  push_cast at h2 h3
  obtain ⟨e2, eval_rename_sum_inr_eq_aeval_map⟩ := product_eq_one_in_with_zero h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, nonzero_weight_existence_main_implication_chains_2])
  refine ⟨nonzero_weight_existence_main_implication_chains_2, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, eval_rename_sum_inr_eq_aeval_map]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, eval_rename_sum_inr_eq_aeval_map]; simp

private theorem discriminant_valuation_eq_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (delta_factor j₀ t₀) = 1 := by
  unfold delta_factor
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem lift_power_series_to_valuation_subring {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem main_theorem_7 : conjunction_p_adic_torsion_hypotheses := by
  intro hDiv h_obtain_2 h_order_weight hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp p_ge_five hprime h_not_in_ideal_2 ht₀ hT hP₀ h_rotation_invariant
    h_approx_bound_6 homogeneous_poly_deriv_at_zero
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨reduction_coordinate_height_dichotomy, h_1728_ne_zero, special_val_eq_one⟩ := valuation_of_special_values_eq_one w p h_not_in_ideal_2
  obtain ⟨power_series_divisibility_instances, x, h_support_finite_4, hx⟩ := h_obtain_2 L j₀ p P₀ hj hp p_ge_five hP₀
  have intertwining_structured_decomposition_partition_3 : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ : ∃ m, m = l % p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm] at h
    exact intertwining_structured_decomposition_partition_3 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have h_nsmul_eq : l • power_series_divisibility_instances = m • power_series_divisibility_instances := by rw [hm, ← h_support_finite_4, mod_addOrderOf_nsmul]
  have h_root_subfield : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, preservation, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := h_order_weight L p j₀ a b l θ power_series_divisibility_instances (x 1) (x m) hp p_ge_five hprime h_support_finite_4
    (by rw [← hx1, one_nsmul]) (by rw [h_nsmul_eq, hxm]) (by rw [preservation, hc1, ← h_root_subfield, h_rotation_invariant, one_nsmul])
  have h_alg_hom := hInt L w p j₀ u φ hp p_ge_five h_not_in_ideal_2 hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨h_alg_hom μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have h_is_integral_4 : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w h_not_in_ideal_2 (fun i hi hip => (h_approx_bound_6 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := lift_power_series_to_valuation_subring _ (x k) (h_is_integral_4 k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have exists_y : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := h_approx_bound_6 k h.1 h.2
      have boolean_component_weight : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, boolean_component_weight⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using exists_y
  obtain ⟨ψ, hψ⟩ := lift_power_series_to_valuation_subring _ φ h_alg_hom
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, constant_coeff_map_ring_hom_valuation_height_bounds_5_2]
    rfl
  have h_is_unit_six : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine valuation_eq_one_is_unit _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, reduction_coordinate_height_dichotomy]
  obtain ⟨c, hc⟩ := descent_divisibility_existence (w.valuation L).valuationSubring hDiv j₀ hj p hp p_ge_five h_is_unit_six
    ⟨t₀, ht₀.le⟩ (valuation_lt_one_in_maximal_ideal _ _ ht₀) power_series_divisibility_instances h_support_finite_4 T hT ξ y
    (fun k hk hkp => by
      simp only [valuation_subring_to_laurent_series, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine valuation_lt_one_in_maximal_ideal _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (h_approx_bound_6 k hk hkp).2)
    (fun k hk hkp => by
      refine valuation_eq_one_is_unit _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, prePsi_map_commutes, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact homogeneous_poly_deriv_at_zero k hk hkp)
    ψ μ g hg
  have hd := discriminant_valuation_eq_one w j₀ t₀ ht₀
  have moller_character_formula : delta_factor j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have h_aeval_cone_plus : w.valuation L (weierstrass_curve_j0_t j₀ t₀).Δ = 1 := by
    rw [discriminant_formula_valuation_height_bounds_5_3, map_mul, special_val_eq_one, hd, one_mul]
  have h_ne_zero_right : (weierstrass_curve_j0_t j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_aeval_cone_plus; exact zero_ne_one h_aeval_cone_plus
  have h_index_set_def : w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) = w.valuation L t₀ ^ delta_exponent j₀ := by
    rw [j_invariant_expansion_special j₀ t₀ hj moller_character_formula h_ne_zero_right, map_div₀, map_mul, h_1728_ne_zero, hd, map_pow]
    simp
  have boolean_component_weight := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, h_aeval_cone_plus, one_pow, one_mul] at boolean_component_weight
  rw [← hψ]
  refine (le_of_eq boolean_component_weight).trans ?_
  change w.valuation L t₀ ^ (delta_exponent j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [h_index_set_def, ← pow_mul]
  calc w.valuation L t₀ ^ (delta_exponent j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (delta_exponent j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end valuation_height_bounds_4
