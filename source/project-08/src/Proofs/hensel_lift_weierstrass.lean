module
public import Proofs.weierstrass_torsion_valuation
public import Proofs.hensel_lemma

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma monomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_j0_t j₀ t).map f = weierstrass_curve_j0_t j₀ (f t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [map_ofNat f]

private lemma delta_nonzero_at_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def hensel_lift_pair {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    (P : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point)
    (Q : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point) : Prop :=
  ∃ (ξ η : K⟦X⟧)
    (h : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Nonsingular
      (HahnSeries.ofPowerSeries ℤ K ξ) (HahnSeries.ofPowerSeries ℤ K η))
    (h₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Nonsingular (constantCoeff ξ)
      (constantCoeff η)),
    P = .some _ _ h ∧ Q = .some _ _ h₀

private lemma point_some_eq_of_coords_eq {F : Type} [CommRing F] {W : Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} (hx : x = x') (hy : y = y') :
    Affine.Point.some x y h = Affine.Point.some x' y' (hx ▸ hy ▸ h) := by
  subst hx hy
  rfl

private lemma hahn_series_inv_of_power_series_inv {K : Type} [Field K] {d : K⟦X⟧} (hd : constantCoeff d ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K d⁻¹ = (HahnSeries.ofPowerSeries ℤ K d)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]

private lemma constant_coeff_inv {K : Type} [Field K] {d : K⟦X⟧} (hd : constantCoeff d ≠ 0) :
    constantCoeff d⁻¹ = (constantCoeff d)⁻¹ := by
  refine (eq_inv_of_mul_eq_one_right ?_)
  rw [← map_mul, PowerSeries.mul_inv_cancel d hd, map_one]

private lemma hensel_lift_add {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {P P' : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {Q Q' : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} (hP : hensel_lift_pair A P Q)
    (hP' : hensel_lift_pair A P' Q') (hx : Q.xRep 0 ≠ Q'.xRep 0) : hensel_lift_pair A (P + P') (Q + Q') := by
  obtain ⟨ξ, η, h, h₀, rfl, rfl⟩ := hP
  obtain ⟨index_map_x, η', h', h₀', rfl, rfl⟩ := hP'
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hd : constantCoeff (ξ - index_map_x) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  have h_phi_eval_eq : φ ξ ≠ φ index_map_x := fun e => hx (by rw [HahnSeries.ofPowerSeries_injective e])
  set ℓ := (η - η') * (ξ - index_map_x)⁻¹
  have e1 : (A.map φ).toAffine.slope (φ ξ) (φ index_map_x) (φ η) (φ η') = φ ℓ := by
    rw [Affine.slope_of_X_ne h_phi_eval_eq, div_eq_mul_inv, map_mul, hahn_series_inv_of_power_series_inv hd, map_sub,
      map_sub]
  have e0 : (A.map constantCoeff).toAffine.slope (constantCoeff ξ) (constantCoeff index_map_x)
      (constantCoeff η) (constantCoeff η') = constantCoeff ℓ := by
    rw [Affine.slope_of_X_ne hx, div_eq_mul_inv, map_mul, constant_coeff_inv hd, map_sub,
      map_sub]
  rw [Affine.Point.add_of_X_ne h_phi_eval_eq, Affine.Point.add_of_X_ne hx]
  exact ⟨_, _, _, _, point_some_eq_of_coords_eq (by rw [e1, Affine.map_addX])
    (by rw [e1, Affine.map_addY]), point_some_eq_of_coords_eq (by rw [e0, Affine.map_addX])
    (by rw [e0, Affine.map_addY])⟩

private lemma hensel_lift_double {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {P : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {Q : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} (hP : hensel_lift_pair A P Q)
    (hQ : Q ≠ -Q) : hensel_lift_pair A (P + P) (Q + Q) := by
  obtain ⟨ξ, η, h, h₀, rfl, rfl⟩ := hP
  set φ := HahnSeries.ofPowerSeries ℤ K
  have hy0 : constantCoeff η ≠ (A.map constantCoeff).toAffine.negY (constantCoeff ξ)
      (constantCoeff η) := by
    intro e
    apply hQ
    rw [Affine.Point.neg_some]
    exact point_some_eq_of_coords_eq rfl e
  have hd : constantCoeff (η - A.toAffine.negY ξ η) ≠ 0 := by
    rwa [map_sub, ← Affine.map_negY, sub_ne_zero]
  have hy : φ η ≠ (A.map φ).toAffine.negY (φ ξ) (φ η) := by
    rw [Affine.map_negY]
    intro e
    apply hy0
    rw [Affine.map_negY]
    exact congrArg _ (HahnSeries.ofPowerSeries_injective e)
  set ℓ := (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) * (η - A.toAffine.negY ξ η)⁻¹
  have hnum : φ (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) = 3 * φ ξ ^ 2 +
      2 * (A.map φ).toAffine.a₂ * φ ξ + (A.map φ).toAffine.a₄ - (A.map φ).toAffine.a₁ * φ η := by
    simp [map_ofNat φ]
  have e1 : (A.map φ).toAffine.slope (φ ξ) (φ ξ) (φ η) (φ η) = φ ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_mul_inv, map_mul, hahn_series_inv_of_power_series_inv hd, hnum,
      map_sub, Affine.map_negY]
  have h_eval_ne_zero_6 : constantCoeff (3 * ξ ^ 2 + 2 * A.a₂ * ξ + A.a₄ - A.a₁ * η) =
      3 * constantCoeff ξ ^ 2 + 2 * (A.map constantCoeff).toAffine.a₂ * constantCoeff ξ +
        (A.map constantCoeff).toAffine.a₄ -
          (A.map constantCoeff).toAffine.a₁ * constantCoeff η := by
    simp [map_ofNat (constantCoeff : K⟦X⟧ →+* K)]
  have e0 : (A.map constantCoeff).toAffine.slope (constantCoeff ξ) (constantCoeff ξ)
      (constantCoeff η) (constantCoeff η) = constantCoeff ℓ := by
    rw [Affine.slope_of_Y_ne rfl hy0, div_eq_mul_inv, map_mul, constant_coeff_inv hd, h_eval_ne_zero_6,
      map_sub, Affine.map_negY]
  rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.add_self_of_Y_ne hy0]
  exact ⟨_, _, _, _, point_some_eq_of_coords_eq (by rw [e1, Affine.map_addX])
    (by rw [e1, Affine.map_addY]), point_some_eq_of_coords_eq (by rw [e0, Affine.map_addX])
    (by rw [e0, Affine.map_addY])⟩

private lemma hensel_lift_scalar_multiple {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧)
    {T : (A.map (HahnSeries.ofPowerSeries ℤ K)).toAffine.Point}
    {P₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Point} {p : ℕ}
    (h5 : 5 ≤ p) (hP₀ : addOrderOf P₀ = p) (hT : hensel_lift_pair A T P₀) :
    ∀ k, 1 ≤ k → k < p → hensel_lift_pair A (k • T) (k • P₀) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; simpa using hT
  | succ k hk ih =>
    intro hkp
    have ih := ih (by omega)
    rw [succ_nsmul, succ_nsmul]
    rcases Nat.lt_or_ge k 2 with transfer_prop_a | transfer_prop_a
    · obtain rfl : k = 1 := by omega
      rw [one_nsmul, one_nsmul]
      refine hensel_lift_double A hT       (fun e => ?_)
      have h2 : (2 : ℕ) • P₀ = 0 := by
        rw [two_nsmul]
        nth_rewrite 2 [e]
        exact add_neg_cancel P₀
      have := Nat.le_of_dvd (by norm_num) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h2)
      omega
    · refine hensel_lift_add A ih hT (fun e => ?_)
      obtain ⟨ξ, η, h, h₀, -, hQ⟩ := ih
      obtain ⟨index_map_x, η', h', h₀', -, hQ'⟩ := hT
      rw [hQ, hQ'] at e
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at e
      rcases Affine.Point.X_eq_iff.mp e with e' | e'
      · rw [← hQ, ← hQ'] at e'
        have h1 : (k - 1) • P₀ = 0 := by
          rw [← add_right_cancel_iff (a := P₀), zero_add, ← succ_nsmul,
            Nat.sub_add_cancel (by omega), e']
        have := Nat.le_of_dvd (by omega) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
        omega
      · rw [← hQ, ← hQ'] at e'
        have h1 : (k + 1) • P₀ = 0 := by rw [succ_nsmul, e', neg_add_cancel]
        have := Nat.le_of_dvd (by omega) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
        omega

private lemma hensel_lift_y_coordinate {K : Type} [Field K] (A : WeierstrassCurve K⟦X⟧) (ξ : K⟦X⟧)
    {y₀ : K} (h₀ : (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.Nonsingular (constantCoeff ξ) y₀)
    (hy : y₀ ≠ (A.map (constantCoeff : K⟦X⟧ →+* K)).toAffine.negY (constantCoeff ξ) y₀) :
    ∃ η : K⟦X⟧, constantCoeff η = y₀ ∧ A.toAffine.Nonsingular ξ η := by
  set g : Polynomial K⟦X⟧ := Polynomial.X ^ 2 + (Polynomial.C (A.a₁ * ξ + A.a₃) * Polynomial.X -
    Polynomial.C (ξ ^ 3 + A.a₂ * ξ ^ 2 + A.a₄ * ξ + A.a₆)) with hg
  have hmonic : g.Monic := Polynomial.monic_X_pow_add (by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num))
  have heq := (Affine.equation_iff' _ _).mp h₀.1
  have hgm : g.map constantCoeff = Polynomial.X ^ 2 +
      (Polynomial.C (constantCoeff (A.a₁ * ξ + A.a₃)) * Polynomial.X -
        Polynomial.C (constantCoeff (ξ ^ 3 + A.a₂ * ξ ^ 2 + A.a₄ * ξ + A.a₆))) := by
    simp only [hg, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have complex_sign_to_zmod2 : ∀ z : K, (g.map constantCoeff).eval z = z ^ 2 +
      (constantCoeff A.a₁ * constantCoeff ξ + constantCoeff A.a₃) * z -
      (constantCoeff ξ ^ 3 + constantCoeff A.a₂ * constantCoeff ξ ^ 2 +
        constantCoeff A.a₄ * constantCoeff ξ + constantCoeff A.a₆) := by
    intro z
    rw [hgm]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, map_add, map_mul, map_pow]
    ring
  have homogeneous_poly_deriv_at_zero : ∀ z : K, (g.map constantCoeff).derivative.eval z = 2 * z +
      (constantCoeff A.a₁ * constantCoeff ξ + constantCoeff A.a₃) := by
    intro z
    rw [hgm]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, map_add, map_mul]
    push_cast
    ring
  obtain ⟨η, h_cc_nonzero, hη⟩ := hensels_lemma_existence g (by rw [hmonic.leadingCoeff]; exact isUnit_one)
    y₀ (by
      rw [complex_sign_to_zmod2]
      simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
      linear_combination heq)
    (by
      rw [homogeneous_poly_deriv_at_zero, isUnit_iff_ne_zero]
      intro e
      apply hy
      simp only [Affine.negY, map_a₁, map_a₃]
      linear_combination e)
  refine ⟨η, h_cc_nonzero, (Affine.nonsingular_iff' _ _).mpr
    ⟨(Affine.equation_iff' _ _).mpr ?_, Or.inr ?_⟩⟩
  · have := hη
    simp only [hg, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at this
    linear_combination this
  · intro e
    have e' := congrArg (constantCoeff : K⟦X⟧ →+* K) e
    simp only [map_add, map_mul, map_ofNat, map_zero, h_cc_nonzero] at e'
    apply hy
    simp only [Affine.negY, map_a₁, map_a₃]
    linear_combination e'

private lemma valuation_eq_one_is_unit {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (r : (w.valuation K).valuationSubring)
    (hr : w.valuation K (r : K) = 1) : IsUnit r := by
  have hr0 : (r : K) ≠ 0 := fun h => by rw [h, map_zero] at hr; exact zero_ne_one hr
  have hmem : (r : K)⁻¹ ∈ (w.valuation K).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hr, inv_one]
  exact ⟨⟨r, ⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ hr0), Subtype.ext (inv_mul_cancel₀ hr0)⟩, rfl⟩

theorem implies_prop_implication_chain_a : division_polynomial_to_laurent_lift := by
  intro hD hS K _ _ j₀ p P₀ hj hp h5 hP₀
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_w : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have build_W_prime_M_F_from_E : ∀ k, 0 < k → k < p → addOrderOf (k • P₀) = p ∧ k • P₀ ≠ 0 := by
    intro k hk hkp
    have kernel_nonzero : k • P₀ ≠ 0 := fun h => by
      have := Nat.le_of_dvd hk (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
      omega
    refine ⟨addOrderOf_eq_prime ?_ kernel_nonzero, kernel_nonzero⟩
    rw [smul_smul, mul_comm, ← smul_smul, ← hP₀, addOrderOf_nsmul_eq_zero, smul_zero]
  have bounded_integral_power_and_root : ∀ k, 0 < k → k < p →
      ((weierstrass_curve_j0_t j₀ (0 : K)).preΨ p).eval ((k • P₀).xRep 0) = 0 := by
    intro k hk hkp
    refine (hD K _ (k • P₀) p (delta_nonzero_at_zero j₀) hodd hp_w (build_W_prime_M_F_from_E k hk hkp).2).mp ?_
    rw [← addOrderOf_nsmul_eq_zero (k • P₀), (build_W_prime_M_F_from_E k hk hkp).1]
  have h_contour_integral_eq := fun k (hk : 0 < k) (hkp : k < p) => hS K j₀ p (k • P₀) hj hp h5 (build_W_prime_M_F_from_E k hk hkp).1
  obtain ⟨A, hA⟩ : ∃ A : WeierstrassCurve K⟦X⟧, A = weierstrass_curve_j0_t j₀ X := ⟨_, rfl⟩
  have h_poly_coeff_nonneg : A.map (constantCoeff : K⟦X⟧ →+* K) = weierstrass_curve_j0_t j₀ 0 := by
    rw [hA, monomial_map_commutes, constantCoeff_X]
  have map_hahn_series_eq : A.map (HahnSeries.ofPowerSeries ℤ K) = weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1) := by
    rw [hA, monomial_map_commutes, HahnSeries.ofPowerSeries_X]
  have h_ne_zero_right := delta_nonzero_at_zero (K := K) j₀
  revert P₀
  rw [← h_poly_coeff_nonneg, ← map_hahn_series_eq]
  intro P₀ hP₀ build_W_prime_M_F_from_E bounded_integral_power_and_root h_contour_integral_eq
  set φ := HahnSeries.ofPowerSeries ℤ K with hφ
  have h_integral_inj_hom : Function.Injective φ := HahnSeries.ofPowerSeries_injective
  obtain ⟨x₀, y₀, h₀, h_poly_decomp⟩ : ∃ x₀ y₀ h₀, P₀ = Affine.Point.some x₀ y₀ h₀ := by
    cases P₀ with
    | zero =>
      rw [← Affine.Point.zero_def, addOrderOf_zero] at hP₀
      omega
    | some x y h => exact ⟨x, y, h, rfl⟩
  have hpX : (p : K⟦X⟧) ≠ 0 := fun h => hp_w (by simpa using congrArg constantCoeff h)
  have h_p_not_even : ¬ Even (p : ℤ) := by
    rw [Int.even_coe_nat]
    exact Nat.not_even_iff_odd.mpr hodd
  have hlead : IsUnit (A.preΨ p).leadingCoeff := by
    rw [leadingCoeff_preΨ A (by exact_mod_cast hpX)]
    simp only [h_p_not_even, ↓reduceIte]
    rw [isUnit_iff_constantCoeff]
    simpa using hp_w
  have h_map_eval_commute : (A.preΨ p).map constantCoeff = (A.map constantCoeff).preΨ p := (map_preΨ _ _ _).symm
  have hneg : P₀ ≠ -P₀ := by
    intro e
    have h2 : (2 : ℕ) • P₀ = 0 := by
      rw [two_nsmul]
      nth_rewrite 2 [e]
      exact add_neg_cancel P₀
    have := Nat.le_of_dvd (by norm_num) (hP₀ ▸ addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega
  have hy : y₀ ≠ (A.map constantCoeff).toAffine.negY x₀ y₀ := by
    intro e
    apply hneg
    rw [h_poly_decomp, Affine.Point.neg_some]
    exact point_some_eq_of_coords_eq rfl e
  obtain ⟨ξ, xi_ne_zero, hξ⟩ := hensels_lemma_existence (A.preΨ p) hlead x₀
    (by rw [h_map_eval_commute]; simpa [h_poly_decomp] using bounded_integral_power_and_root 1 one_pos (by omega))
    (by rw [h_map_eval_commute, isUnit_iff_ne_zero]; simpa [h_poly_decomp] using (h_contour_integral_eq 1 one_pos (by omega)).1)
  obtain ⟨η, h_cc_nonzero, hns⟩ := hensel_lift_y_coordinate A ξ (y₀ := y₀) (xi_ne_zero ▸ h₀) (xi_ne_zero ▸ hy)
  set T : (A.map φ).toAffine.Point :=
    Affine.Point.some (φ ξ) (φ η) ((Affine.map_nonsingular A h_integral_inj_hom ξ η).mpr hns) with ht_def
  have hT : hensel_lift_pair A T P₀ :=
    ⟨ξ, η, _, xi_ne_zero ▸ h_cc_nonzero ▸ h₀, rfl, h_poly_decomp.trans (point_some_eq_of_coords_eq xi_ne_zero.symm h_cc_nonzero.symm)⟩
  have hΔ : (A.map φ).Δ ≠ 0 := by
    rw [map_Δ]
    intro e
    apply h_ne_zero_right
    rw [← h_poly_coeff_nonneg, map_Δ, (map_eq_zero_iff φ h_integral_inj_hom).mp e, map_zero]
  have hpL : (p : LaurentSeries K) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero_iff φ h_integral_inj_hom).mpr hpX
  have hpT : p • T = 0 := by
    refine (hD _ (A.map φ) T p hΔ hodd hpL (Affine.Point.some_ne_zero _)).mpr ?_
    simp only [ht_def, Affine.Point.xRep_some, Matrix.cons_val_zero]
    rw [map_preΨ, Polynomial.eval_map_apply, hξ, map_zero]
  have hmul := hensel_lift_scalar_multiple A h5 hP₀ hT
  have hx : ∀ k, ∃ h_witness_33 : K⟦X⟧, 0 < k → k < p → (k • T).xRep 0 = φ h_witness_33 ∧
      constantCoeff h_witness_33 = (k • P₀).xRep 0 ∧ (A.preΨ p).eval h_witness_33 = 0 := by
    intro k
    by_cases hk : 0 < k ∧ k < p
    · obtain ⟨h_witness_33, h_derivation_witness, h, h', e1, e2⟩ := hmul k hk.1 hk.2
      refine ⟨h_witness_33, fun _ _ => ⟨by rw [e1]; rfl, by rw [e2]; rfl, ?_⟩⟩
      have hz : p • (k • T) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpT, smul_zero]
      have h_length_bound_3 : k • T ≠ 0 := by rw [e1]; exact Affine.Point.some_ne_zero _
      have := (hD _ (A.map φ) (k • T) p hΔ hodd hpL h_length_bound_3).mp hz
      rw [e1, map_preΨ] at this
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at this
      rw [Polynomial.eval_map_apply] at this
      exact (map_eq_zero_iff φ h_integral_inj_hom).mp this
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose xs hxs using hx
  refine ⟨T, xs, addOrderOf_eq_prime hpT (Affine.Point.some_ne_zero _),
    fun k hk hkp => ⟨(hxs k hk hkp).1, (hxs k hk hkp).2.1, ?_⟩⟩
  intro approx_construction w hw hint n
  set R := (w.valuation K).valuationSubring with hR
  set ι : R →+* K := R.subtype with hι
  have hle : ∀ m : ℕ, w.valuation K (m : K) ≤ 1 := fun m => by
    simpa using w.valuation_le_one (m : 𝓞 K)
  have hvp : w.valuation K (p : K) = 1 := by
    refine le_antisymm (hle p) ?_
    have reduction_coordinate_height_dichotomy : w.valuation K (6 : K) ≤ 1 := by simpa using hle 6
    calc (1 : _) = w.valuation K (6 : K) * w.valuation K (p : K) := by rw [← map_mul, hw]
      _ ≤ 1 * w.valuation K (p : K) := by gcongr
      _ = _ := one_mul _
  set B := weierstrass_curve_j0_t j₀ (X : R⟦X⟧) with hB
  have hBA : B.map (PowerSeries.map ι) = A := by rw [hB, hA, monomial_map_commutes, PowerSeries.map_X]
  have hfR : (B.preΨ p).map (PowerSeries.map ι) = A.preΨ p := by rw [← map_preΨ, hBA]
  have hcomp : (constantCoeff : K⟦X⟧ →+* K).comp (PowerSeries.map ι) =
      ι.comp constantCoeff := RingHom.ext fun φ => constant_coeff_map_ring_hom_valuation_height_bounds_5_2 ι φ
  have map_const_pre_psi : ((B.preΨ p).map constantCoeff).map ι = (A.map constantCoeff).preΨ p := by
    rw [Polynomial.map_map, ← hcomp, ← Polynomial.map_map, hfR, map_preΨ]
  have hint' : ∀ i, 0 < i → i < p → w.valuation K ((i • (k • P₀)).xRep 0) ≤ 1 := by
    intro i hi hip
    rw [smul_smul, ← mod_addOrderOf_nsmul, hP₀]
    refine hint _ (Nat.pos_of_ne_zero fun h => ?_) (Nat.mod_lt _ hp.pos)
    rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · have := Nat.le_of_dvd hi h'; omega
    · have := Nat.le_of_dvd hk h'; omega
  have homogeneous_poly_deriv_at_zero := (h_contour_integral_eq k hk hkp).2 approx_construction w hw hint'
  set a : R := ⟨(k • P₀).xRep 0, hint k hk hkp⟩ with ha
  have h₁ : IsUnit (((B.preΨ p).map constantCoeff).derivative.eval a) := by
    refine valuation_eq_one_is_unit w _ ?_
    change w.valuation K (ι _) = 1
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, map_const_pre_psi]
    exact homogeneous_poly_deriv_at_zero
  have h₀ : ((B.preΨ p).map constantCoeff).eval a = 0 := by
    apply Subtype.val_injective
    change ι _ = ι 0
    rw [map_zero, ← Polynomial.eval_map_apply, map_const_pre_psi]
    exact bounded_integral_power_and_root k hk hkp
  have h_has_fderiv_2 : IsUnit ((p : ℕ) : R) := valuation_eq_one_is_unit w _ (by simpa using hvp)
  have l_eq_x : IsUnit (B.preΨ p).leadingCoeff := by
    have h_p_ne_zero : ((p : ℤ) : R⟦X⟧) ≠ 0 := fun h =>
      h_has_fderiv_2.ne_zero (by simpa using congrArg constantCoeff h)
    rw [leadingCoeff_preΨ B h_p_ne_zero]
    simp only [h_p_not_even, ↓reduceIte]
    rw [isUnit_iff_constantCoeff]
    simpa using h_has_fderiv_2
  obtain ⟨lin_map, hensel_lemma_result, card_le_k⟩ := hensels_lemma_existence (B.preΨ p) l_eq_x a h₀ h₁
  have is_unit_preserved_under_ring_map := hensel_lift_compat_ring_hom ι (B.preΨ p) a h₁ hensel_lemma_result card_le_k (ψ := xs k)
    (by rw [(hxs k hk hkp).2.1]; rfl) (by rw [hfR]; exact (hxs k hk hkp).2.2)
  rw [← is_unit_preserved_under_ring_map, coeff_map]
  exact (coeff n lin_map).2

end valuation_height_bounds_4
