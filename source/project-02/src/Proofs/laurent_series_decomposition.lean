import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting HahnSeries

variable {R : Type} [CommRing R]

private theorem of_int_power_series_negative_coeff_zero (q : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R q).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  simp at hn
  omega

private theorem power_series_shift_decomposition_hahn_series_coefficient_bounds (x : R⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with h | h
  · rw [of_int_power_series_negative_coeff_zero _ h, hx _ (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem single_one_pow_mul_single_neg (a : ℕ) :
    (single (1 : ℤ) (1 : R)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem single_one_coeff_properties :
    (single (1 : ℤ) (1 : R)).coeff 1 = 1 ∧ ∀ n < (1 : ℤ), (single (1 : ℤ) (1 : R)).coeff n = 0 := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [coeff_single_of_ne (by omega)]

private theorem unit_root_is_one {a : ℕ} (hunit : IsUnit (a : R)) {v : PowerSeries R}
    (cons_le_sum_pairs : PowerSeries.constantCoeff v = 1) (hva : v ^ a = 1) : v = 1 := by
  have h_geom_sum := geom_sum_mul v a
  rw [hva, sub_self] at h_geom_sum
  have hsum : IsUnit (∑ i ∈ Finset.range a, v ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [map_sum, cons_le_sum_pairs] using hunit
  exact sub_eq_zero.mp ((hsum.mul_right_eq_zero).mp h_geom_sum)

theorem tensor_decomposition_valuation_bound : place_lift_to_absolute_value_alias_prop := by
  intro hex h_closed_bound R _ a y ha hunit hy
  have hs := single_one_coeff_properties (R := R)
  have hsa := single_one_pow_mul_single_neg (R := R) a
  have house_one_le_one_house_function_and_theta_polynomials : ((1 : Rˣ) : R) = 1 := Units.val_one
  have uniq : ∀ Φ₁ Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, graded_automorphism 1 Φ₁ → Φ₁ y = single (-(a : ℤ)) 1 → graded_automorphism 1 Φ₂ →
      Φ₂ y = single (-(a : ℤ)) 1 → Φ₂ = Φ₁ := by
    intro Φ₁ Φ₂ h₁ h_eq_6 h₂ h_phi_eq_6
    have h₁s : graded_automorphism 1⁻¹ Φ₁.symm := (((h_closed_bound R).2 1).2 Φ₁ h₁).1
    have hθ : graded_automorphism 1 (Φ₁.symm.trans Φ₂) := by
      have := (((h_closed_bound R).2 1⁻¹).2 Φ₁.symm h₁s).2.1 1 Φ₂ h₂
      rwa [inv_one, one_mul] at this
    set θ := Φ₁.symm.trans Φ₂ with h_theta_def
    have zero_lin_term_eq_one : θ (single (-(a : ℤ)) 1) = single (-(a : ℤ)) 1 := by
      rw [h_theta_def, AlgEquiv.trans_apply, ← h_eq_6, AlgEquiv.symm_apply_apply, h_phi_eq_6, h_eq_6]
    set t := θ (single 1 1) with ht
    have htc := hθ 1 (single 1 1) hs.2
    have htV := power_series_shift_decomposition_hahn_series_coefficient_bounds t 1 htc.1
    set V := PowerSeries.mk fun n : ℕ => t.coeff (n + 1) with h_eval_5
    have hV0 : PowerSeries.constantCoeff V = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_eval_5, PowerSeries.coeff_mk, Nat.cast_zero, zero_add, ht, htc.2, hs.1]
      simp
    have hypotheses_imply_all_satisfying : t ^ a * single (-(a : ℤ)) 1 = 1 := by
      rw [ht, ← map_pow, ← zero_lin_term_eq_one, ← map_mul, hsa, map_one]
    have main_result_instance_witt_vector_weight_filtration : V ^ a = 1 := by
      apply ofPowerSeries_injective (Γ := ℤ)
      rw [map_pow, map_one]
      rw [htV, mul_pow] at hypotheses_imply_all_satisfying
      calc ofPowerSeries ℤ R V ^ a
          = (single (1 : ℤ) (1 : R) ^ a * single (-(a : ℤ)) 1) * ofPowerSeries ℤ R V ^ a := by
            rw [hsa, one_mul]
        _ = 1 := by rw [← hypotheses_imply_all_satisfying]; ring
    have hV : V = 1 := unit_root_is_one hunit hV0 main_result_instance_witt_vector_weight_filtration
    have height_one_spectrum_of_maximal : θ (single 1 1) = single 1 1 := by
      rw [← ht, htV, hV, (ofPowerSeries ℤ R).map_one, mul_one]
    have theta_is_refl : θ = AlgEquiv.refl :=
      (hex R 1 (single 1 1) (by rw [house_one_le_one_house_function_and_theta_polynomials]; exact hs.1) hs.2).unique ⟨hθ, height_one_spectrum_of_maximal⟩ ⟨(h_closed_bound R).1, rfl⟩
    refine AlgEquiv.ext fun x => ?_
    have hx := congrArg (fun Θ : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => Θ (Φ₁ x)) theta_is_refl
    simpa [h_theta_def] using hx
  have hyp := power_series_shift_decomposition_hahn_series_coefficient_bounds y (-(a : ℤ)) hy.2
  set p := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with poly_map_exists
  have hp0 : PowerSeries.constantCoeff p = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, poly_map_exists, PowerSeries.coeff_mk]
    simpa using hy.1
  obtain ⟨r, hr, hr1⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries R)})
    (Polynomial.X ^ a - Polynomial.C p) (Polynomial.monic_X_pow_sub_C p ha.ne') 1
    (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hp0])
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa [Polynomial.derivative_X_pow] using hunit)
  have hra : r ^ a = p := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hr
  have hr0 : PowerSeries.constantCoeff r = ((1 : Rˣ) : R) := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hr1
    simpa [sub_eq_zero] using hr1
  set q := PowerSeries.invOfUnit r 1 with hq_def
  have hrq : r * q = 1 := PowerSeries.mul_invOfUnit r 1 hr0
  set w := single (1 : ℤ) (1 : R) * ofPowerSeries ℤ R q with h_w_def_2
  have hw : w ^ a * y = 1 := by
    have hqp : ofPowerSeries ℤ R q ^ a * ofPowerSeries ℤ R p = 1 := by
      rw [← map_pow, ← map_mul, ← hra, ← mul_pow, mul_comm q r, hrq, one_pow, map_one]
    calc w ^ a * y
        = (single (1 : ℤ) (1 : R) ^ a * single (-(a : ℤ)) 1) *
            (ofPowerSeries ℤ R q ^ a * ofPowerSeries ℤ R p) := by
          rw [hyp, h_w_def_2, mul_pow]; ring
      _ = 1 := by rw [hsa, hqp, one_mul]
  have hw1 : w.coeff 1 = ((1 : Rˣ) : R) := by
    have h := coeff_single_mul_add (r := (1 : R)) (x := ofPowerSeries ℤ R q) (a := (0 : ℤ)) (b := 1)
    rw [zero_add] at h
    rw [h_w_def_2, h, one_mul, ← Nat.cast_zero, ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hq_def, PowerSeries.constantCoeff_invOfUnit, inv_one]
  have h_w_lt_ceil_add_one : ∀ n < (1 : ℤ), w.coeff n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    rw [h_w_def_2, coeff_single_mul_add, of_int_power_series_negative_coeff_zero _ (by omega), mul_zero]
  obtain ⟨Ψ, ⟨hΨ, cont_diff_eventually⟩, -⟩ := hex R 1 w hw1 h_w_lt_ceil_add_one
  have hΦ : graded_automorphism 1 Ψ.symm := by
    have := (((h_closed_bound R).2 1).2 Ψ hΨ).1
    rwa [inv_one] at this
  have phi_x_none_eq : Ψ.symm y = single (-(a : ℤ)) 1 := by
    apply Ψ.injective
    rw [AlgEquiv.apply_symm_apply]
    have h₁ : Ψ (single (-(a : ℤ)) 1) * w ^ a = 1 := by
      rw [← cont_diff_eventually, ← map_pow, ← map_mul, mul_comm, hsa, map_one]
    calc y = y * (Ψ (single (-(a : ℤ)) 1) * w ^ a) := by rw [h₁, mul_one]
      _ = (w ^ a * y) * Ψ (single (-(a : ℤ)) 1) := by ring
      _ = Ψ (single (-(a : ℤ)) 1) := by rw [hw, one_mul]
  exact ⟨Ψ.symm, ⟨hΦ, phi_x_none_eq⟩, fun Φ₂ ⟨h₂, h_phi_eq_6⟩ => uniq _ _ hΦ phi_x_none_eq h₂ h_phi_eq_6⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
