module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4
namespace weierstrass_curve_j_invariant_2
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma nonarchimedean_absorption {K : Type} [Field K] {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (boolean_component_weight a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using boolean_component_weight (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma nonarchimedean_nat_le_one_weierstrass_curve_j_invariant_2 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (boolean_component_weight : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  boolean_component_weight.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma b2_of_j_curve_eq_one (j : K) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).b₂ = 1 := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.b₂]

private lemma b4_of_j_curve_formula (j : K) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).b₄ = -72 / (j - 1728) := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.b₄]; ring

private lemma b6_of_j_curve_formula (j : K) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).b₆ = -4 / (j - 1728) := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.b₆]; ring

private lemma b8_of_j_curve_formula (j : K) (hD : j - 1728 ≠ 0) :
    (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.b₈]; field_simp; ring

private lemma c4_of_j_curve_formula (j : K) (hD : j - 1728 ≠ 0) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).c₄ = j / (j - 1728) := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma c6_of_j_curve_formula (j : K) (hD : j - 1728 ≠ 0) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).c₆ = -j / (j - 1728) := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma discriminant_of_j_curve_formula (j : K) (hD : j - 1728 ≠ 0) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma c4_cubed_over_delta_equals_j (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).c₄ ^ 3 / (weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j).Δ = j := by
  rw [c4_of_j_curve_formula j hD, discriminant_of_j_curve_formula j hD]; field_simp

private lemma inverse_power_ratio_simplification (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma quadratic_expansion_identity [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma j_invariant_base_change_formula (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem exists_tate_curve_reduced (h_module : variable_change_x_scaling) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (boolean_component_weight : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (j_invariant_variant W))) :
    ∃ (eisenstein_series_bounds_2 : WeierstrassCurve F) (primrec_snd_unpair r : F), eisenstein_series_bounds_2.Δ ≠ 0 ∧ primrec_snd_unpair ≠ 0 ∧
      minimal_model_condition v (eisenstein_series_bounds_2.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) eisenstein_series_bounds_2.Δ) * v (algebraMap F (AlgebraicClosure F) (j_invariant_variant W)) = 1 ∧
      ∃ e : weierstrass_points_algebraic_closure eisenstein_series_bounds_2 ≃+ weierstrass_points_algebraic_closure W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ primrec_snd_unpair * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := j_invariant_variant W with h_j_def_2
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have h_j_bound_2 : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (nonarchimedean_nat_le_one_weierstrass_curve_j_invariant_2 boolean_component_weight n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine nonarchimedean_absorption boolean_component_weight ?_
    rw [AbsoluteValue.map_neg]; simpa using h_j_bound_2 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine nonarchimedean_absorption boolean_component_weight ?_
    rw [hD]; simpa using h_j_bound_2 1296
  set eisenstein_series_bounds_2 := weierstrass_curve_from_j_invariant_weierstrass_curve_j_invariant_2 j with h_w_nonneg
  have h_ne_zero_right : eisenstein_series_bounds_2.Δ ≠ 0 := by rw [h_w_nonneg, discriminant_of_j_curve_formula j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have h_scaled_degree_bound : v (φ eisenstein_series_bounds_2.b₈) = x⁻¹ := by
    rw [h_w_nonneg, b8_of_j_curve_formula j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have h_vanishing_lift : v (φ eisenstein_series_bounds_2.b₄) ≤ x⁻¹ := by
    rw [h_w_nonneg, b4_of_j_curve_formula j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using nonarchimedean_nat_le_one_weierstrass_curve_j_invariant_2 boolean_component_weight 72
    nlinarith [inv_pos.mpr hx0]
  have h_last_component_5 : v (φ eisenstein_series_bounds_2.b₆) ≤ x⁻¹ := by
    rw [h_w_nonneg, b6_of_j_curve_formula j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using nonarchimedean_nat_le_one_weierstrass_curve_j_invariant_2 boolean_component_weight 4
    nlinarith [inv_pos.mpr hx0]
  have extended_node_to_base : minimal_model_condition v (eisenstein_series_bounds_2.baseChange K) := by
    simp only [minimal_model_condition, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [h_w_nonneg, b2_of_j_curve_eq_one, map_one, AbsoluteValue.map_one], by rw [h_scaled_degree_bound]; exact h_vanishing_lift,
      by rw [h_scaled_degree_bound]; exact h_last_component_5, by rw [h_scaled_degree_bound]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at h_scaled_degree_bound; exact (inv_pos.mpr hx0).ne' h_scaled_degree_bound.symm
  have h_valuation_eq_6 : v (φ eisenstein_series_bounds_2.Δ) * x = 1 := by
    rw [h_w_nonneg, discriminant_of_j_curve_formula j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := eisenstein_series_bounds_2.baseChange K with h_k_exists_2
  have h_is_elliptic : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have is_elliptic : E'.IsElliptic := ⟨by
    rw [h_k_exists_2, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr h_ne_zero_right)⟩
  have j_eq_j_prime : E.j = E'.j := by
    rw [@j_invariant_base_change_formula F _ _ W h_is_elliptic, @j_invariant_base_change_formula F _ _ eisenstein_series_bounds_2 is_elliptic, h_w_nonneg, c4_cubed_over_delta_equals_j j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' j_eq_j_prime
  have h_c_sq_bound : φ eisenstein_series_bounds_2.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, h_k_exists_2, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have h_c6_eq : φ eisenstein_series_bounds_2.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, h_k_exists_2, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ eisenstein_series_bounds_2.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, h_k_exists_2, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have h_c4_eq : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [h_j_def_2, j_invariant_variant, h]; simp
  have h_c6_ne_zero_3 : eisenstein_series_bounds_2.c₆ ≠ 0 := by
    rw [h_w_nonneg, c6_of_j_curve_formula j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set primrec_snd_unpair := eisenstein_series_bounds_2.c₄ * W.c₆ / (eisenstein_series_bounds_2.c₆ * W.c₄) with hu2
  have h_c6_scaled : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr h_c6_ne_zero_3; rw [h_c6_eq, h, mul_zero]
  have h_phi_snd_unpair_sq : φ primrec_snd_unpair = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, h_c_sq_bound, h_c6_eq]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr h_c4_eq
    simp only [Units.val_inv_eq_inv_val]
    exact inverse_power_ratio_simplification _ _ _ hu0 this h_c6_scaled
  set r := (primrec_snd_unpair * eisenstein_series_bounds_2.b₂ - W.b₂) / 12 with hr
  have h_adjoin_ratio : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, h_phi_snd_unpair_sq, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact quadratic_expansion_identity _ _ _ hu0
  have h_snd_ne_zero : primrec_snd_unpair ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← h_phi_snd_unpair_sq, h, map_zero]
  refine ⟨eisenstein_series_bounds_2, primrec_snd_unpair, r, h_ne_zero_right, h_snd_ne_zero, extended_node_to_base, by rw [hx] at h_valuation_eq_6; exact h_valuation_eq_6, ?_⟩
  have h := h_module K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, h_phi_snd_unpair_sq, h_adjoin_ratio]

end weierstrass_curve_j_invariant_2
end valuation_height_bounds_4
