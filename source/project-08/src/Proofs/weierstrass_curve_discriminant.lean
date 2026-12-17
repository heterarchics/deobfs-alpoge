module
public import Proofs.weierstrass_torsion_formula

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve

private lemma monomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_j0_t j₀ t).map f = weierstrass_curve_j0_t j₀ (f t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private lemma discriminant_commutes_with_ring_map_valuation_height_bounds_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (x : R) : weierstrass_cubic_polynomial (W.map f) (f x) = f (weierstrass_cubic_polynomial W x) := by
  simp [weierstrass_cubic_polynomial, map_b₂, map_b₄, map_b₆, map_ofNat]

open Classical in
private lemma discriminant_product_formula_valuation_height_bounds_5_5 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (P : W.toAffine.Point) (xs : ℕ → F) (hxs : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = xs k)
    (hΔ : W.Δ ≠ 0) (hp : 0 < p) :
    modified_c4_invariant W p P * W.Δ ^ p =
      (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W.b₂ * xs k + W.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (xs k)) ^ 2 := by
  unfold modified_c4_invariant division_polynomial_product
  rw [Finset.sum_congr rfl fun k hk => by rw [hxs k hk],
    Finset.prod_congr rfl fun k hk => by rw [hxs k hk]]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma delta_nonzero_at_zero (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

open Classical in
private lemma constant_coeff_reduction_mod_p {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : 0 < p) (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).toAffine.Point)
    (T₀ : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point) (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_const_coeff_eq : ∀ k ∈ Finset.Ico 1 p, constantCoeff (xs k) = (k • T₀).xRep 0) (J : K⟦X⟧)
    (left_kernel_of_one_minus_eps : modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J) :
    constantCoeff J = modified_c4_invariant (weierstrass_curve_j0_t j₀ (0 : K)) p T₀ := by
  set ψ := HahnSeries.ofPowerSeries ℤ K
  set W₀ : WeierstrassCurve K⟦X⟧ := weierstrass_curve_j0_t j₀ (X : K⟦X⟧)
  have hE : weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀ = W₀.map ψ := by
    rw [monomial_map_commutes, HahnSeries.ofPowerSeries_X]
  have h_disjoint_surj_2 : weierstrass_curve_j0_t j₀ (0 : K) = W₀.map constantCoeff := by
    rw [monomial_map_commutes, constantCoeff_X]
  have h_aeval_witt_jacobian : constantCoeff W₀.Δ ≠ 0 := by
    rw [← map_Δ, ← h_disjoint_surj_2]; exact delta_nonzero_at_zero K j₀
  have delta_ne_zero : W₀.Δ ≠ 0 := fun h => h_aeval_witt_jacobian (by rw [h, map_zero])
  have hc₄ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).c₄ = ψ W₀.c₄ := by rw [hE, map_c₄]
  have hb₂ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).b₂ = ψ W₀.b₂ := by rw [hE, map_b₂]
  have h_4 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).b₄ = ψ W₀.b₄ := by rw [hE, map_b₄]
  have hΔ : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀).Δ = ψ W₀.Δ := by rw [hE, map_Δ]
  have htc : ∀ x, weierstrass_cubic_polynomial (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) (ψ x) = ψ (weierstrass_cubic_polynomial W₀ x) := by
    intro x; rw [hE, discriminant_commutes_with_ring_map_valuation_height_bounds_5]
  have h_psi_2 : ψ W₀.Δ ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]
    exact fun h => delta_ne_zero (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h)
  have hL := discriminant_product_formula_valuation_height_bounds_5_5 (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) p T (fun k => ψ (xs k)) hxs
    (by rw [hΔ]; exact h_psi_2) hp
  rw [left_kernel_of_one_minus_eps, hc₄, hb₂, h_4, hΔ, Finset.prod_congr rfl fun k _ => htc (xs k)] at hL
  have hN : J * W₀.Δ ^ p = (W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W₀ (xs k)) ^ 2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] using hL
  have hc := congrArg constantCoeff hN
  simp only [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] at hc
  have hR := discriminant_product_formula_valuation_height_bounds_5_5 (weierstrass_curve_j0_t j₀ (0 : K)) p T₀ (fun k => constantCoeff (xs k))
    (fun k hk => (h_const_coeff_eq k hk).symm) (delta_nonzero_at_zero K j₀) hp
  have c4_eq_constant_coeff : (weierstrass_curve_j0_t j₀ (0 : K)).c₄ = constantCoeff W₀.c₄ := by rw [h_disjoint_surj_2, map_c₄]
  have b2_eq_const_coeff : (weierstrass_curve_j0_t j₀ (0 : K)).b₂ = constantCoeff W₀.b₂ := by rw [h_disjoint_surj_2, map_b₂]
  have b4_eq_const_coeff : (weierstrass_curve_j0_t j₀ (0 : K)).b₄ = constantCoeff W₀.b₄ := by rw [h_disjoint_surj_2, map_b₄]
  have h_delta_eq_const : (weierstrass_curve_j0_t j₀ (0 : K)).Δ = constantCoeff W₀.Δ := by rw [h_disjoint_surj_2, map_Δ]
  have h_weierstrass_cubic : ∀ x, weierstrass_cubic_polynomial (weierstrass_curve_j0_t j₀ (0 : K)) (constantCoeff x) =
      constantCoeff (weierstrass_cubic_polynomial W₀ x) := by
    intro x; rw [h_disjoint_surj_2, discriminant_commutes_with_ring_map_valuation_height_bounds_5]
  rw [c4_eq_constant_coeff, b2_eq_const_coeff, b4_eq_const_coeff, h_delta_eq_const, Finset.prod_congr rfl fun k _ => h_weierstrass_cubic (xs k)] at hR
  exact mul_right_cancel₀ (pow_ne_zero p h_aeval_witt_jacobian) (hc.trans hR.symm)

private lemma hahn_series_curve_discriminant_nonzero (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_j0_t j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  intro h
  apply delta_nonzero_at_zero K j₀
  have e : weierstrass_curve_j0_t j₀ (0 : K) = (weierstrass_curve_j0_t j₀ (X : K⟦X⟧)).map constantCoeff := by
    rw [monomial_map_commutes, constantCoeff_X]
  rw [e, map_Δ, h, map_zero]

private lemma j_invariant_hahn_series_eq_map (K : Type) [Field K] (j₀ : ℤ) :
    weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀ = (weierstrass_curve_j0_t j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [monomial_map_commutes, HahnSeries.ofPowerSeries_X]

private lemma j_invariant_expansion_formula {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (S : K⟦X⟧)
    (h : (weierstrass_curve_j0_t j₀ (X : K⟦X⟧)).c₄ ^ 3 = (S + (j₀ : K⟦X⟧)) * (weierstrass_curve_j0_t j₀ (X : K⟦X⟧)).Δ) :
    j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) - (j₀ : LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K S := by
  have hΔ : HahnSeries.ofPowerSeries ℤ K (weierstrass_curve_j0_t j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h' => hahn_series_curve_discriminant_nonzero K j₀
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h')
  unfold j_invariant_variant
  rw [j_invariant_hahn_series_eq_map, map_c₄, map_Δ, sub_eq_iff_eq_add, div_eq_iff hΔ, ← map_pow, h,
    map_mul, map_add, map_intCast]

private lemma j_invariant_at_1728_expansion (K : Type) [Field K] [CharZero K] :
    j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((1728 : K) • (X ^ 2 * (1 - X ^ 2)⁻¹)) := by
  apply j_invariant_expansion_formula
  have boolean_component_weight : (1 - X ^ 2 : K⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [weierstrass_curve_j0_t, ite_true, WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    smul_eq_C_mul, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 2) * boolean_component_weight

private lemma j_invariant_at_0_expansion (K : Type) [Field K] [CharZero K] :
    j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((-1728 : K) • (X ^ 3 * (1 - X ^ 3)⁻¹)) := by
  apply j_invariant_expansion_formula
  have boolean_component_weight : (1 - X ^ 3 : K⟦X⟧) * (1 - X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [weierstrass_curve_j0_t, show ((0 : ℤ) = 1728) = False by decide, ite_false,
    WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, smul_eq_C_mul, map_neg, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 3) * boolean_component_weight

private lemma rescale_invariant_decomposition {K : Type} [Field K] (J : K⟦X⟧) (ζ : K) (e : ℕ) (he : e ≠ 0)
    (j : K) (left_kernel_of_one_minus_eps : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) (h0 : constantCoeff J = j) :
    J - C j =
      (PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J).subst ((X : K⟦X⟧) ^ e) := by
  ext n
  rw [coeff_subst_X_pow he, map_sub, coeff_C]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right e m)), coeff_mk,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he)]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false (mul_ne_zero he hm)), sub_zero]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h : n = 0 => hn (h ▸ dvd_zero e))), sub_zero]
    have h1 := congrArg (coeff n) left_kernel_of_one_minus_eps
    rw [coeff_rescale] at h1
    have h2 : (ζ ^ n - 1) * coeff n J = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hζ n hn))

private lemma power_series_trunc_split {K : Type} [Field K] (φ : K⟦X⟧) (μ : ℕ) :
    φ = (trunc μ φ : K⟦X⟧) + X ^ μ * PowerSeries.mk fun n => coeff (n + μ) φ := by
  ext n
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul', coeff_mk]
  by_cases h : n < μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), zero_add, Nat.sub_add_cancel (by omega)]

private lemma subst_trunc_remainder_split {K : Type} [Field K] (φ S : K⟦X⟧) (hS : HasSubst S)
    (μ : ℕ) : φ.subst S - Polynomial.aeval S (trunc μ φ) =
      S ^ μ * (PowerSeries.mk fun n => coeff (n + μ) φ).subst S := by
  nth_rw 1 [power_series_trunc_split φ μ]
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_coe hS]
  ring

private lemma rescale_invariant_substitution_existence {K : Type} [Field K] (J : K⟦X⟧) (j c ζ : K) (e : ℕ)
    (he : e ≠ 0) (hc : c ≠ 0) (left_kernel_of_one_minus_eps : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1)
    (h0 : constantCoeff J = j) :
    ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) ∧
      φ.subst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) = J - C j := by
  have boolean_component_weight : (1 - X : K⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  set σ : K⟦X⟧ := c • (X * (1 - X)⁻¹) with sigma_def
  have h_sigma_exists : constantCoeff σ = 0 := by simp [σ]
  have h_coeff_one : coeff 1 σ = c := by
    simp [σ, coeff_succ_X_mul]
  have hσ1 : IsUnit (coeff 1 σ) := by rw [h_coeff_one]; exact hc.isUnit
  have hXe : HasSubst ((X : K⟦X⟧) ^ e) := HasSubst.X_pow he
  have hw : (1 - X ^ e : K⟦X⟧) * (1 - X ^ e)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [zero_pow he])
  have h_sum_eq_10 : σ.subst ((X : K⟦X⟧) ^ e) = c • (X ^ e * (1 - X ^ e)⁻¹) := by
    have h1 : σ * (1 - X) = c • X := by
      rw [sigma_def, smul_mul_assoc, mul_assoc, mul_comm _ (1 - X), boolean_component_weight, mul_one]
    clear_value σ
    have h2 := congrArg (substAlgHom hXe) h1
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at h2
    calc σ.subst ((X : K⟦X⟧) ^ e)
        = σ.subst ((X : K⟦X⟧) ^ e) * (1 - X ^ e) * (1 - X ^ e)⁻¹ := by rw [mul_assoc, hw, mul_one]
      _ = c • (X ^ e * (1 - X ^ e)⁻¹) := by rw [h2, smul_mul_assoc]
  have h_ball_sphere_product : HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [zero_pow he])
  set H : K⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J
  have hH := rescale_invariant_decomposition J ζ e he j left_kernel_of_one_minus_eps hζ h0
  refine ⟨H.subst (σ.substInvOfIsUnit hσ1), ?_, h_ball_sphere_product, ?_⟩
  · exact constantCoeff_subst_eq_zero (constantCoeff_substInvOfIsUnit _ _) H (by simp [H])
  · rw [← h_sum_eq_10, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h_sigma_exists) hXe,
      subst_comp_subst_apply (HasSubst.substInvOfIsUnit σ hσ1)
        (HasSubst.of_constantCoeff_zero' h_sigma_exists),
      subst_substInvOfIsUnit_left σ h_sigma_exists hσ1, X_subst, hH]

private lemma aeval_commutes_with_ofPowerSeries {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma cube_root_of_unity_order {K : Type} [Field K] [CharZero K] (θ : K)
    (hθ : θ ^ 2 + θ + 1 = 0) : ∀ n, ¬ 3 ∣ n → θ ^ n ≠ 1 := by
  have h3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
  intro n hn h
  have infimum_related_value : θ ^ n = θ ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have h_three_le_iterate : (3 : K) ≠ 0 := by norm_num
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · rw [infimum_related_value, hr, pow_one] at h
    exact h_three_le_iterate (by linear_combination hθ - (θ + 2) * h)
  · rw [infimum_related_value, hr] at h
    exact h_three_le_iterate (by linear_combination (θ - 1) * h - (θ - 2) * hθ)

private lemma neg_one_odd_power_ne_one {K : Type} [Field K] [CharZero K] :
    ∀ n, ¬ 2 ∣ n → (-1 : K) ^ n ≠ 1 := by
  intro n hn
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

open Classical in
theorem combined_implication_formal_tangent_vectors : combined_implication_chain_valuation_height_bounds_5 := by
  intro h_main_result_6 h_intro_var_20 h_decomp_6 K _ _ p j₀ a b l θ T x₁ x_power_series hp p_ge_five hπ hT h₁ hₗ h_rotation_invariant
  obtain ⟨T₀, hT₀, hk⟩ := h_main_result_6 K j₀ p T x₁ hp p_ge_five hT h₁
  choose! xs hxs h_const_coeff_eq using hk
  obtain ⟨J, left_kernel_of_one_minus_eps, h_kernel_prop⟩ := h_intro_var_20 K p j₀ a b l θ T x₁ x_power_series hp p_ge_five hπ hT h₁ hₗ h_rotation_invariant
    fun k hk hkp => ⟨xs k, (hxs k hk hkp)⟩
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have ring_equiv_mul_div_identity : 0 < l % p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdl : (p : ℤ) ∣ l := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hπ.1 with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩
      · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
      · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h_one_le_norm : xs 1 = x₁ := by
    apply hinj
    rw [← hxs 1 one_pos hp.one_lt, one_smul, h₁]
  have xs_mod_p_eq : xs (l % p) = x_power_series := by
    apply hinj
    rw [← hxs (l % p) ring_equiv_mul_div_identity (Nat.mod_lt _ hp.pos), ← hT, mod_addOrderOf_nsmul, hₗ]
  have h_x_rep_eq_2 : (l • T₀).xRep 0 = j0_scaled_x j₀ θ (T₀.xRep 0) := by
    have e1 := h_const_coeff_eq 1 one_pos hp.one_lt
    have el := h_const_coeff_eq (l % p) ring_equiv_mul_div_identity (Nat.mod_lt _ hp.pos)
    rw [h_one_le_norm, one_smul] at e1
    rw [xs_mod_p_eq, ← hT₀, mod_addOrderOf_nsmul] at el
    rw [← el, ← e1]
    exact h_rotation_invariant
  have j_squared_eq_neg_one : constantCoeff J = j₀ := by
    rw [constant_coeff_reduction_mod_p j₀ p hp.pos T T₀ xs (fun k hk => hxs k (by
        simp at hk; omega) (by simp at hk; omega)) (fun k hk => h_const_coeff_eq k (by
        simp at hk; omega) (by simp at hk; omega)) J left_kernel_of_one_minus_eps]
    exact h_decomp_6 K p j₀ a b l θ T₀ hp p_ge_five hπ hT₀ h_x_rep_eq_2
  obtain ⟨c, ζ, e, he, hc, neg_vector_bound, hζ, h_existence_condition⟩ : ∃ (c ζ : K) (e : ℕ), e ≠ 0 ∧ c ≠ 0 ∧
      rescale ζ J = J ∧ (∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) ∧
      j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) - (j₀ : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (c • (X ^ e * (1 - X ^ e)⁻¹)) := by
    rcases hπ.1 with ⟨rfl, -, -, -⟩ | ⟨rfl, hθ, -, -⟩
    · exact ⟨1728, -1, 2, two_ne_zero, by norm_num, by simpa using h_kernel_prop,
        neg_one_odd_power_ne_one, j_invariant_at_1728_expansion K⟩
    · exact ⟨-1728, θ, 3, three_ne_zero, by norm_num, by simpa using h_kernel_prop,
        cube_root_of_unity_order θ hθ, j_invariant_at_0_expansion K⟩
  obtain ⟨φ, phi_bound, hS, quasiconvex_descendant⟩ := rescale_invariant_substitution_existence J (j₀ : K) c ζ e he hc neg_vector_bound hζ j_squared_eq_neg_one
  refine ⟨φ, phi_bound, fun μ => ⟨(PowerSeries.mk fun n => coeff (n + μ) φ).subst
    (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧), ?_⟩⟩
  have key := subst_trunc_remainder_split φ _ hS μ
  rw [quasiconvex_descendant] at key
  simp only [map_intCast] at key
  rw [left_kernel_of_one_minus_eps, h_existence_condition, aeval_commutes_with_ofPowerSeries, ← map_pow, ← map_mul, ← key, map_sub, map_sub, map_intCast]

end valuation_height_bounds_4
