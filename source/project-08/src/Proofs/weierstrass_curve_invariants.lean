module
public import Proofs.elliptic_torsion_specialization

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve


private lemma trunc_two_of_vanishing_constant_coeff {K : Type} [Field K] (φ : K⟦X⟧) (h : constantCoeff φ = 0) :
    trunc 2 φ = Polynomial.C (coeff 1 φ) * Polynomial.X := by
  ext m
  rw [coeff_trunc, Polynomial.coeff_C_mul_X]
  rcases m with _ | _ | m
  · simp [h]
  · simp
  · simp

private lemma hahn_series_of_nonzero_constant_coeff {K : Type} [Field K] {f : K⟦X⟧} (h : constantCoeff f ≠ 0) :
    HahnSeries.ofPowerSeries ℤ K f ≠ 0 := by
  intro h0
  apply h
  have : f = 0 := HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
  simp [this]

open Classical in
private lemma c4_of_scaled_curve_sum {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) : (weierstrass_curve_modified W p T).c₄ = W.c₄ +
      120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) := by
  simp only [weierstrass_curve_modified, weierstrass_sum_a4_correction, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  field_simp
  ring

open Classical in
private lemma j_invariant_as_c4_cubed_over_delta {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : 1 ≤ p)
    (h : (weierstrass_curve_modified W p T).Δ * (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) :
    modified_c4_invariant W p T = (weierstrass_curve_modified W p T).c₄ ^ 3 / (weierstrass_curve_modified W p T).Δ := by
  have hp' : W.Δ ^ p ≠ 0 := pow_ne_zero _ hΔ
  have hD : (weierstrass_curve_modified W p T).Δ ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h
    exact hp' h.symm
  have hP : (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0)) ^ 2 ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at h
    exact hp' h.symm
  have house_pow_le_pow_house : W.Δ ^ (p - 1) * W.Δ = W.Δ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  unfold modified_c4_invariant division_polynomial_product
  rw [← c4_of_scaled_curve_sum]
  field_simp
  rw [mul_assoc _ (W.Δ ^ (p - 1)), house_pow_le_pow_house, ← h]
  ring

open Classical in
private lemma delta_nonzero_for_scaled_point {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (h : (weierstrass_curve_modified W p T).Δ * (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0)) ^ 2 =
      W.Δ ^ p) : (weierstrass_curve_modified W p T).Δ ≠ 0 := by
  rintro h0
  rw [h0, zero_mul] at h
  exact pow_ne_zero _ hΔ h.symm

private lemma c4_and_delta_of_curve_1728 (K : Type) [Field K] :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).c₄ = 1296 ∧ (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).Δ =
      1259712 * (1 - HahnSeries.ofPowerSeries ℤ K X ^ 2) := by
  refine ⟨?_, ?_⟩ <;>
    simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma of_curve_1728 (K : Type) [Field K] [CharZero K] :
    j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 2 : K⟦X⟧) ≠ 0 := by simp
  have hu := hahn_series_of_nonzero_constant_coeff h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 2)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := c4_and_delta_of_curve_1728 K
  simp only [map_sub, map_one, map_pow] at hu hinv
  unfold j_invariant_variant
  rw [hc, hΔ, map_mul, map_pow, map_mul, hinv]
  simp only [map_ofNat, Int.cast_ofNat]
  field_simp
  ring

private lemma coeff_one_phi_for {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T =
      (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T).c₄ ^ 3 /
        (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T).Δ)
    (hD : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T).Δ ≠ 0)
    (hC : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 + b ^ 2 = p) (h_theta_3 : θ' ^ 2 + 1 = 0)
    (valuation_compat_3 : constantCoeff C = (a + b * θ') ^ 4 * 1296) (h_poly_coeff_nonneg : constantCoeff A = 0)
    (hrel : (p : K) * 1296 ^ 2 * coeff 1 A = constantCoeff C ^ 2 * 46656)
    (hφ : formal_tangent_vector_condition p 1728 T φ) : coeff 1 φ * p ^ 2 = (a + b * θ') ^ 4 := by
  obtain ⟨phi_bound, h_phi_mu_eq⟩ := hφ
  obtain ⟨g, hg⟩ := h_phi_mu_eq 2
  rw [trunc_two_of_vanishing_constant_coeff φ phi_bound, of_curve_1728] at hg
  have delta_ne_zero_5 : 1728 * (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have transc_rank_props : modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← delta_ne_zero_5, hQ, hC]
    field_simp
  obtain ⟨A', rfl⟩ := X_dvd_iff.mpr h_poly_coeff_nonneg
  have key : (1728 * C ^ 3 - 1728 * (C ^ 3 - (X * A') ^ 2) -
      PowerSeries.C (coeff 1 φ) * (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) * (C ^ 3 - (X * A') ^ 2) :
        K⟦X⟧) =
      (X ^ 2 * (1728 * (1 - X ^ 2)⁻¹)) ^ 2 * g * (C ^ 3 - (X * A') ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hg transc_rank_props ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_ofNat,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination (HahnSeries.ofPowerSeries ℤ K C ^ 3 -
      (HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K A') ^ 2) * hg - transc_rank_props
  have h3 : (X : K⟦X⟧) ^ 2 * (1728 * A' ^ 2 -
      PowerSeries.C (coeff 1 φ) * (1728 * (1 - X ^ 2)⁻¹) * (C ^ 3 - X ^ 2 * A' ^ 2) -
      X ^ 2 * (1728 * (1 - X ^ 2)⁻¹) ^ 2 * g * (C ^ 3 - X ^ 2 * A' ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [map_sub, map_mul, map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one,
    constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one,
    mul_one, zero_mul, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have reduction_coordinate_height_dichotomy : coeff 1 (X * A') = constantCoeff A' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [reduction_coordinate_height_dichotomy] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b * θ') = p := by linear_combination hab - (b : K) ^ 2 * h_theta_3
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have map_alg_ne_zero : constantCoeff C ≠ 0 := by
    rw [valuation_compat_3]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff C ^ 3 * 1296 ^ 4 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ map_alg_ne_zero) (by norm_num))
  linear_combination (-(1296 ^ 4 * (p : K) ^ 2) / 1728) * h5 +
    ((p : K) * 1296 ^ 2 * constantCoeff A' + constantCoeff C ^ 2 * 46656) * hrel +
    constantCoeff C ^ 3 * 46656 ^ 2 * valuation_compat_3

private lemma c4_and_delta_of_curve_0 (K : Type) [Field K] :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).c₄ = 1296 * HahnSeries.ofPowerSeries ℤ K X ∧ (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).Δ =
      1259712 * (HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1) := by
  refine ⟨?_, ?_⟩ <;>
    simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      ← HahnSeries.ofPowerSeries_X] <;> ring

private lemma of_curve_0 (K : Type) [Field K] [CharZero K] :
    j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) := by
  have h1 : constantCoeff (1 - X ^ 3 : K⟦X⟧) ≠ 0 := by simp
  have hu := hahn_series_of_nonzero_constant_coeff h1
  have hinv : HahnSeries.ofPowerSeries ℤ K ((1 - X ^ 3)⁻¹) =
      (HahnSeries.ofPowerSeries ℤ K (1 - X ^ 3))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, PowerSeries.inv_mul_cancel _ h1, map_one])
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨hc, hΔ⟩ := c4_and_delta_of_curve_0 K
  simp only [map_sub, map_one, map_pow] at hu hinv
  have hu' : HahnSeries.ofPowerSeries ℤ K X ^ 3 - 1 ≠ 0 := by
    intro h0
    apply hu
    linear_combination -h0
  unfold j_invariant_variant
  rw [hc, hΔ, map_mul, map_pow, map_neg, map_mul, hinv]
  simp only [map_ofNat, Int.cast_zero, sub_zero]
  field_simp
  ring

private lemma coeff_one_phi_for_j0 {K : Type} [Field K] [CharZero K] (p : ℕ) (a b : ℤ) (θ' : K)
    (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).toAffine.Point) (φ C A : K⟦X⟧) (hp : (p : K) ≠ 0)
    (hQ : modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T =
      (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T).c₄ ^ 3 /
        (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T).Δ)
    (hD : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T).Δ ≠ 0)
    (hC : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A)
    (hab : (a : K) ^ 2 - a * b + b ^ 2 = p) (h_theta_3 : θ' ^ 2 + θ' + 1 = 0)
    (valuation_compat_3 : constantCoeff C = 0) (h_poly_coeff_nonneg : constantCoeff A = (a + b * θ') ^ 6 * 46656)
    (hrel : (p : K) * 46656 * coeff 1 C = constantCoeff A * 1296)
    (hφ : formal_tangent_vector_condition p 0 T φ) : coeff 1 φ * p ^ 3 = (a + b * θ') ^ 6 := by
  obtain ⟨phi_bound, h_phi_mu_eq⟩ := hφ
  obtain ⟨g, hg⟩ := h_phi_mu_eq 2
  rw [trunc_two_of_vanishing_constant_coeff φ phi_bound, of_curve_0] at hg
  have delta_ne_zero_5 : 1728 * (weierstrass_curve_modified (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T).Δ =
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) := by
    rw [WeierstrassCurve.c_relation, hC, hA, map_sub, map_pow, map_pow]
  have transc_rank_props : modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T *
      HahnSeries.ofPowerSeries ℤ K (C ^ 3 - A ^ 2) = 1728 * HahnSeries.ofPowerSeries ℤ K C ^ 3 := by
    rw [← delta_ne_zero_5, hQ, hC]
    field_simp
  obtain ⟨C', rfl⟩ := X_dvd_iff.mpr valuation_compat_3
  have key : (1728 * (X * C') ^ 3 -
      PowerSeries.C (coeff 1 φ) * (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) * ((X * C') ^ 3 - A ^ 2) :
        K⟦X⟧) =
      (X ^ 3 * -(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * ((X * C') ^ 3 - A ^ 2) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat] at hg transc_rank_props ⊢
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Int.cast_zero, sub_zero,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply] at hg
    linear_combination ((HahnSeries.ofPowerSeries ℤ K X * HahnSeries.ofPowerSeries ℤ K C') ^ 3 -
      HahnSeries.ofPowerSeries ℤ K A ^ 2) * hg - transc_rank_props
  have h3 : (X : K⟦X⟧) ^ 3 * (1728 * C' ^ 3 -
      PowerSeries.C (coeff 1 φ) * -(1728 * (1 - X ^ 3)⁻¹) * (X ^ 3 * C' ^ 3 - A ^ 2) -
      X ^ 3 * (-(1728 * (1 - X ^ 3)⁻¹)) ^ 2 * g * (X ^ 3 * C' ^ 3 - A ^ 2)) = 0 := by
    linear_combination key
  have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 X_ne_zero)
  have h5 := congrArg constantCoeff h4
  simp only [mul_neg, neg_mul, sub_neg_eq_add, even_two, Even.neg_pow, map_sub, map_add, map_mul,
    map_pow, constantCoeff_C, constantCoeff_inv, constantCoeff_one, constantCoeff_X, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one, mul_one, zero_mul,
    zero_sub, neg_zero, constantCoeff_zero] at h5
  rw [show constantCoeff (1728 : K⟦X⟧) = 1728 from map_ofNat _ _] at h5
  have reduction_coordinate_height_dichotomy : coeff 1 (X * C') = constantCoeff C' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
  rw [reduction_coordinate_height_dichotomy] at hrel
  have hκ : ((a : K) + b * θ') ≠ 0 := by
    intro h0
    have hn : ((a : K) + b * θ') * (a - b - b * θ') = p := by
      linear_combination hab - (b : K) ^ 2 * h_theta_3
    rw [h0, zero_mul] at hn
    exact hp hn.symm
  have h_second_component_9 : constantCoeff A ≠ 0 := by
    rw [h_poly_coeff_nonneg]
    exact mul_ne_zero (pow_ne_zero _ hκ) (by norm_num)
  apply mul_left_cancel₀ (show (constantCoeff A ^ 2 * 46656 ^ 3 : K) ≠ 0 from
    mul_ne_zero (pow_ne_zero _ h_second_component_9) (by norm_num))
  linear_combination (-(46656 ^ 3 * (p : K) ^ 3) / 1728) * h5 +
    (((p : K) * 46656 * constantCoeff C') ^ 2 +
      (p : K) * 46656 * constantCoeff C' * (constantCoeff A * 1296) +
      (constantCoeff A * 1296) ^ 2) * hrel +
    constantCoeff A ^ 2 * 1296 ^ 3 * h_poly_coeff_nonneg

theorem main_implication_chain_2 : main_implication_chain_2_valuation_height_bounds_5_3 := by
  intro transc_rank_props h_adjoin_le_q K _ _ p j₀ a b l θ T x₁ x_power_series φ hp p_ge_five h_intro_b hT hx₁ hxl h_rotation_invariant hφ
  obtain ⟨C, A, θ', hC, hA, p_j_eq_two_false⟩ := h_adjoin_le_q K p j₀ a b l θ T x₁ x_power_series hp p_ge_five h_intro_b hT hx₁ hxl h_rotation_invariant
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hp_w : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases p_j_eq_two_false with ⟨rfl, h_theta_3, valuation_compat_3, h_poly_coeff_nonneg, hrel⟩ | ⟨rfl, h_theta_3, valuation_compat_3, h_poly_coeff_nonneg, hrel⟩
  · have hΔ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).Δ ≠ 0 := by
      rw [(c4_and_delta_of_curve_1728 K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := hahn_series_of_nonzero_constant_coeff (K := K) (f := 1 - X ^ 2) (by simp)
      simpa using this
    have hV := transc_rank_props (LaurentSeries K) (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) p T hΔ hp p_ge_five hT
    have hab : a ^ 2 + b ^ 2 = (p : ℤ) := by
      rcases h_intro_b.1 with ⟨_, _, h, _⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    refine ⟨a, b, θ', Or.inl ⟨rfl, h_theta_3, hab, ?_⟩⟩
    exact coeff_one_phi_for p a b θ' T φ C A hp_w (j_invariant_as_c4_cubed_over_delta _ p T hΔ hp.one_lt.le hV)
      (delta_nonzero_for_scaled_point _ p T hΔ hV) hC hA (by exact_mod_cast hab) h_theta_3 valuation_compat_3 h_poly_coeff_nonneg hrel hφ
  · have hΔ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).Δ ≠ 0 := by
      rw [(c4_and_delta_of_curve_0 K).2]
      refine mul_ne_zero (by norm_num) ?_
      have := hahn_series_of_nonzero_constant_coeff (K := K) (f := X ^ 3 - 1) (by simp)
      simpa using this
    have hV := transc_rank_props (LaurentSeries K) (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) p T hΔ hp p_ge_five hT
    have hab : a ^ 2 - a * b + b ^ 2 = (p : ℤ) := by
      rcases h_intro_b.1 with ⟨h, _⟩ | ⟨_, _, h, _⟩
      · norm_num at h
      · exact h
    refine ⟨a, b, θ', Or.inr ⟨rfl, h_theta_3, hab, ?_⟩⟩
    exact coeff_one_phi_for_j0 p a b θ' T φ C A hp_w (j_invariant_as_c4_cubed_over_delta _ p T hΔ hp.one_lt.le hV)
      (delta_nonzero_for_scaled_point _ p T hΔ hV) hC hA (by exact_mod_cast hab) h_theta_3 valuation_compat_3 h_poly_coeff_nonneg hrel hφ

end valuation_height_bounds_4
