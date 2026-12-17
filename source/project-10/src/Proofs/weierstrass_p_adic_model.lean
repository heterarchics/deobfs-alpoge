module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve valuation_height_bounds_4.abc_discriminant_gcd

private theorem weierstrass_b2_zero_for_short_form {R : Type*} [CommRing R] (a b : R) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve R).b₂ = 0 := by
  simp [b₂]

private theorem weierstrass_c4_short_form {R : Type*} [CommRing R] (a b : R) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve R).c₄ = -48 * a := by
  simp [c₄, b₂, b₄]
  ring

private theorem weierstrass_curve_delta_formula {R : Type*} [CommRing R] (a b : R) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve R).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp [Δ, b₂, b₄, b₆, b₈]
  ring

variable {p : ℕ} [Fact p.Prime]

private theorem base_change_to_qpad_short_form (A B : ℤ) :
    (weierstrass_curve_from_int A B).baseChange ℚ_[p] = ⟨0, 0, 0, A, B⟩ := by
  ext <;> simp [weierstrass_curve_from_int, baseChange]

private theorem p_adic_integral_lift {ξ : ℚ_[p]} {T : ℕ} (h : ‖ξ‖ ≤ (p : ℝ) ^ (-T : ℤ)) :
    ∃ x : ℤ_[p], (p : ℤ_[p]) ^ T ∣ x ∧ (x : ℚ_[p]) = ξ := by
  have hp : (p : ℚ_[p]) ^ T ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hn : ‖ξ / (p : ℚ_[p]) ^ T‖ ≤ 1 := by
    rw [norm_div, Padic.norm_p_pow, div_le_one (zpow_pos (by exact_mod_cast
      (Fact.out : p.Prime).pos) _)]
    exact h
  refine ⟨(p : ℤ_[p]) ^ T * ⟨_, hn⟩, dvd_mul_right _ _, ?_⟩
  change (p : ℚ_[p]) ^ T * (ξ / (p : ℚ_[p]) ^ T) = ξ
  field_simp

private theorem p_adic_norm_of_12_lower_bound : (p : ℝ) ^ (-2 : ℤ) ≤ ‖(12 : ℚ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  rw [show (12 : ℚ_[p]) = ((12 : ℤ) : ℚ_[p]) by norm_num]
  have h12 : ¬ ((p : ℤ) ^ 3 ∣ 12) := by
    intro h
    have h' : p ^ 3 ∣ 12 := by exact_mod_cast h
    have hle := Nat.le_of_dvd (by norm_num) h'
    have hp3 : p < 3 := by
      by_contra hc
      have := Nat.pow_le_pow_left (not_lt.1 hc) 3
      omega
    have := hp.two_le
    interval_cases p
    norm_num at h'
  have hlt : (p : ℝ) ^ (-3 : ℤ) < ‖((12 : ℤ) : ℚ_[p])‖ :=
    not_le.1 fun h ↦ h12 ((Padic.norm_int_le_pow_iff_dvd 12 3).1 (by exact_mod_cast h))
  have h0 : ((12 : ℤ) : ℚ_[p]) ≠ 0 := by norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation h0] at hlt ⊢
  have := (zpow_lt_zpow_iff_right₀ hp1).1 hlt
  exact zpow_le_zpow_right₀ hp1.le (by omega)

private theorem p_adic_norm_product_bound {ι d : ℚ_[p]} {n k : ℤ} (j : ℕ) (hι : ‖ι‖ = (p : ℝ) ^ (-n))
    (hd : ‖d‖ ≤ (p : ℝ) ^ (-k)) : ‖ι ^ j * d‖ ≤ (p : ℝ) ^ (-(j * n + k)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, norm_pow, hι, ← zpow_natCast, ← zpow_mul,
    show -(j * n + k) = -n * j + -k by ring, zpow_add₀ hp.ne']
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem approximate_model_existence_weierstrass_curve_modular_arithmetic_2 : approximate_model_existence_weierstrass_curve_modular_arithmetic_3 := by
  intro p _ A B W hD ⟨C, hC⟩
  rw [base_change_to_qpad_short_form] at hC
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ha₁ := congrArg a₁ hC
  have ha₂ := congrArg a₂ hC
  have ha₃ := congrArg a₃ hC
  have h_a4_zero := congrArg a₄ hC
  have a6_ne_zero_2 := congrArg a₆ hC
  have hb₂ := congrArg b₂ hC
  have hc₄ := congrArg c₄ hC
  have hΔ := congrArg Δ hC
  rw [variableChange_b₂, weierstrass_b2_zero_for_short_form, baseChange, map_b₂, PadicInt.algebraMap_apply] at hb₂
  rw [variableChange_c₄, weierstrass_c4_short_form, baseChange, map_c₄, PadicInt.algebraMap_apply] at hc₄
  rw [variableChange_Δ, weierstrass_curve_delta_formula, baseChange, map_Δ, PadicInt.algebraMap_apply] at hΔ
  have dual_alg_hom : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ≠ 0 := Units.ne_zero _
  obtain ⟨ι, hι⟩ : ∃ ι : ℚ_[p], ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = ι := ⟨_, rfl⟩
  rw [hι] at hb₂ hc₄ hΔ dual_alg_hom
  have hD' : ((elliptic_curve_discriminant A B : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hD
  have delta_ne_zero_4 : ((W.Δ : ℤ_[p]) : ℚ_[p]) = ι ^ 12 * ((-(16 * elliptic_curve_discriminant A B) : ℤ) : ℚ_[p]) := by
    rw [← hΔ]
    push_cast [elliptic_curve_discriminant]
    ring
  have delta_eq_pow : W.Δ ≠ 0 := by
    intro h
    rw [h, PadicInt.coe_zero] at delta_ne_zero_4
    exact mul_ne_zero (pow_ne_zero _ dual_alg_hom) (by push_cast; simpa using hD') delta_ne_zero_4.symm
  have boolean_component_weight : (W.Δ.valuation : ℤ) = 12 * ι.valuation + padicValInt p (16 * elliptic_curve_discriminant A B) := by
    rw [← PadicInt.valuation_coe, delta_ne_zero_4, Padic.valuation_mul (pow_ne_zero _ dual_alg_hom)
      (by push_cast; simpa using hD'), Padic.valuation_pow, Padic.valuation_intCast,
      show padicValInt p (-(16 * elliptic_curve_discriminant A B)) = padicValInt p (16 * elliptic_curve_discriminant A B) by
        simp [padicValInt]]
    push_cast
    ring
  have h_padic_norm_eq : ‖ι‖ = (p : ℝ) ^ (-ι.valuation) := Padic.norm_eq_zpow_neg_valuation dual_alg_hom
  refine ⟨delta_eq_pow, fun hlt ↦ ?_, fun A' B' M T hA hB hT₁ hT₂ ↦ ?_⟩
  · obtain ⟨k, ⟨m, hm⟩, hk⟩ := p_adic_integral_lift (ξ := ι) (T := 1)
      (h_padic_norm_eq ▸ zpow_le_zpow_right₀ hp1.le (by omega))
    have h_four_le_b_pow : ((48 : ℤ_[p]) : ℚ_[p]) = 48 := by simpa using PadicInt.coe_natCast (p := p) 48
    have hc : ((W.c₄ : ℤ_[p]) : ℚ_[p]) = ((48 * (p : ℤ_[p]) ^ 4 * (-(A : ℤ_[p]) * m ^ 4) : ℤ_[p]) :
        ℚ_[p]) := by
      rw [← hc₄, ← hk, hm]
      push_cast [h_four_le_b_pow]
      ring
    exact ⟨_, Subtype.ext hc⟩
  · have h_val_nonneg : ‖((A' - A : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(M : ℤ)) :=
      (Padic.norm_int_le_pow_iff_dvd _ _).2 hA.dvd
    have d_le_b : ‖((B' - B : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(M : ℤ)) :=
      (Padic.norm_int_le_pow_iff_dvd _ _).2 hB.dvd
    have hr : ‖ι ^ 2 * C.r‖ ≤ (p : ℝ) ^ (2 : ℤ) := by
      have hb : ‖ι ^ 2 * C.r‖ * ‖(12 : ℚ_[p])‖ ≤ 1 := by
        rw [← norm_mul, show ι ^ 2 * C.r * 12 = ((W.b₂ : ℤ_[p]) : ℚ_[p]) by rw [← hb₂]; ring]
        exact W.b₂.2
      calc ‖ι ^ 2 * C.r‖ = ‖ι ^ 2 * C.r‖ * (p : ℝ) ^ (-2 : ℤ) * (p : ℝ) ^ (2 : ℤ) := by
            rw [mul_assoc, ← zpow_add₀ hp0.ne']
            norm_num
        _ ≤ 1 * (p : ℝ) ^ (2 : ℤ) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left p_adic_norm_of_12_lower_bound (norm_nonneg _)).trans hb
        _ = _ := one_mul _
    have hx := p_adic_norm_product_bound 4 h_padic_norm_eq h_val_nonneg
    obtain ⟨x, h_prod_ne_zero_2, hxq⟩ := p_adic_integral_lift (T := T)
      (hx.trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)))
    obtain ⟨y, hyT, fr_implies_property⟩ := p_adic_integral_lift (T := T)
      (ξ := ι ^ 6 * ((B' - B : ℤ) : ℚ_[p]) + ι ^ 2 * C.r * (ι ^ 4 * ((A' - A : ℤ) : ℚ_[p])))
      ((Padic.nonarchimedean _ _).trans (max_le
        ((p_adic_norm_product_bound 6 h_padic_norm_eq d_le_b).trans (zpow_le_zpow_right₀ hp1.le (by push_cast; omega)))
        (by
          rw [norm_mul]
          refine (mul_le_mul hr hx (norm_nonneg _) (by positivity)).trans ?_
          rw [← zpow_add₀ hp0.ne']
          exact zpow_le_zpow_right₀ hp1.le (by push_cast; omega))))
    have height_bounds_all : C • (⟨0, 0, 0, A', B'⟩ : WeierstrassCurve ℚ_[p]) =
        (⟨W.a₁, W.a₂, W.a₃, W.a₄ + x, W.a₆ + y⟩ : WeierstrassCurve ℤ_[p]).baseChange ℚ_[p] := by
      ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        map_a₆, PadicInt.algebraMap_apply, PadicInt.coe_add] at ha₁ ha₂ ha₃ h_a4_zero a6_ne_zero_2 ⊢
      · exact ha₁
      · exact ha₂
      · exact ha₃
      · rw [hxq, ← h_a4_zero, ← hι]
        push_cast
        ring
      · rw [fr_implies_property, ← a6_ne_zero_2, ← hι]
        push_cast
        ring
    refine ⟨⟨W.a₁, W.a₂, W.a₃, W.a₄ + x, W.a₆ + y⟩,
      ⟨C, by rw [base_change_to_qpad_short_form]; exact height_bounds_all⟩, rfl, rfl, rfl, by simpa using h_prod_ne_zero_2,
      by simpa using hyT, ?_⟩
    have delta_ne_zero := congrArg Δ height_bounds_all
    rw [variableChange_Δ, weierstrass_curve_delta_formula, baseChange, map_Δ, PadicInt.algebraMap_apply, hι] at delta_ne_zero
    apply Subtype.ext
    push_cast
    rw [← delta_ne_zero, ← hΔ]
    push_cast [elliptic_curve_discriminant]
    ring

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
