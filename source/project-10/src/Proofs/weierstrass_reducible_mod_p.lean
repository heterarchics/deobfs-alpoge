module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_int_div_p_iff_zmod_zero_valuation_height_bounds_5 (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem weierstrass_a3_zero_implies_a4_a6_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0) (h_3 : V.b₄ = 0) (coefficients_integral : V.b₆ = 0) :
    V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [b₄, ha₃] at h_3
  rw [b₆, ha₃] at coefficients_integral
  have h₄ : (2 : F) * V.a₄ = 0 := by linear_combination h_3
  have h₆ : (2 : F) ^ 2 * V.a₆ = 0 := by linear_combination coefficients_integral
  simpa [h2] using And.intro h₄ h₆

private theorem weierstrass_a3_zero_c4_zero_delta_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {V : WeierstrassCurve F} (ha₃ : V.a₃ = 0)
    (hb₂ : V.b₂ = 0) (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : V.a₄ = 0 ∧ V.a₆ = 0 := by
  rw [c₄, hb₂] at hc
  rw [Δ, hb₂] at hΔ
  have h_3 : V.b₄ = 0 := by
    have h : (2 : F) ^ 3 * 3 * V.b₄ = 0 := by linear_combination -hc
    simpa [h2, h3] using h
  have coefficients_integral : V.b₆ = 0 := by
    have h : (3 : F) ^ 3 * V.b₆ ^ 2 = 0 := by linear_combination -hΔ - 8 * V.b₄ ^ 2 * h_3
    simpa [h3] using h
  exact weierstrass_a3_zero_implies_a4_a6_zero h2 ha₃ h_3 coefficients_integral

private def reducible_to_short_form (V : WeierstrassCurve (ZMod p)) : Prop :=
  ∃ C : VariableChange (ZMod p), C.u = 1 ∧
    (C • V).a₃ = 0 ∧ (C • V).a₄ = 0 ∧ (C • V).a₆ = 0 ∧ (C • V).b₂ = 0

private theorem reducible_mod_2 (V : WeierstrassCurve (ZMod 2)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : reducible_to_short_form V := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 12 * V.b₄ * h2
  rw [hb₂] at hΔ
  have coefficients_integral : V.b₆ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination -hΔ - (4 * V.b₄ ^ 3 + 13 * V.b₆ ^ 2) * h2
  have ha₁ : V.a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₂] at hb₂
    linear_combination hb₂ - 2 * V.a₂ * h2
  have ha₃ : V.a₃ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    rw [b₆] at coefficients_integral
    linear_combination coefficients_integral - 2 * V.a₆ * h2
  obtain ⟨t, ht⟩ : ∃ t, t = V.a₆ + V.a₄ ^ 2 + V.a₄ ^ 2 * V.a₂ + V.a₄ ^ 3 := ⟨_, rfl⟩
  have iterated_bounds : V.a₄ ^ 2 = V.a₄ := ZMod.pow_card _
  have chi_in_weighted_set : t ^ 2 = t := ZMod.pow_card _
  refine ⟨⟨1, V.a₄, 0, t⟩, rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₃, variableChange_a₄, variableChange_a₆, variableChange_b₂,
      inv_one, Units.val_one, one_pow, one_mul]
  · linear_combination ha₃ + V.a₄ * ha₁ + t * h2
  · linear_combination 3 * iterated_bounds + (2 * V.a₄ + V.a₄ * V.a₂) * h2 - t * ha₁
  · linear_combination -chi_in_weighted_set - t * ha₃ - V.a₄ * t * ha₁ - ht
  · linear_combination hb₂ + 6 * V.a₄ * h2

private theorem reducible_mod_3 (V : WeierstrassCurve (ZMod 3)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : reducible_to_short_form V := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [c₄] at hc
  rw [Δ] at hΔ
  have hb₂ : V.b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
    linear_combination hc + 8 * V.b₄ * h3
  rw [hb₂] at hΔ
  have h_3 : V.b₄ = 0 := pow_eq_zero_iff three_ne_zero |>.1 <| by
    linear_combination hΔ + (3 * V.b₄ ^ 3 + 9 * V.b₆ ^ 2) * h3
  have hF : V.b₆ ^ 3 = V.b₆ := ZMod.pow_card _
  set C : VariableChange (ZMod 3) := ⟨1, -V.b₆, 0, V.a₃ - V.b₆ * V.a₁⟩ with hC
  have h_a3_zero : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination (V.a₃ - V.b₆ * V.a₁) * h3
  have hb2_applied : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hb₂ - 4 * V.b₆ * h3
  have h_not_sq_dvd : (C • V).b₄ = 0 := by
    simp only [hC, variableChange_b₄, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination h_3 - V.b₆ * hb₂ + 2 * V.b₆ ^ 2 * h3
  have h_weierstrass_b : (C • V).b₆ = 0 := by
    simp only [hC, variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination -hF - 2 * V.b₆ * h_3 + V.b₆ ^ 2 * hb₂ - V.b₆ ^ 3 * h3
  obtain ⟨h₄, h₆⟩ := weierstrass_a3_zero_implies_a4_a6_zero (by decide) h_a3_zero h_not_sq_dvd h_weierstrass_b
  exact ⟨C, rfl, h_a3_zero, h₄, h₆, hb2_applied⟩

private theorem reducible_mod_p_large (hp : 5 ≤ p) (V : WeierstrassCurve (ZMod p))
    (hc : V.c₄ = 0) (hΔ : V.Δ = 0) : reducible_to_short_form V := by
  have kernel_nonzero {n : ℕ} (h0 : 0 < n) (hn : n < 5) : (n : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n p).1 h)
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast kernel_nonzero (n := 2) (by norm_num) (by norm_num)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast kernel_nonzero (n := 3) (by norm_num) (by norm_num)
  have h12 : (12 : ZMod p) ≠ 0 := by
    rw [show (12 : ZMod p) = 2 ^ 2 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 2 h2) h3
  set C : VariableChange (ZMod p) :=
    ⟨1, -V.b₂ / 12, 0, -(V.a₃ - V.b₂ / 12 * V.a₁) / 2⟩ with hC
  have h_a3_zero : (C • V).a₃ = 0 := by
    simp only [hC, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have hb2_applied : (C • V).b₂ = 0 := by
    simp only [hC, variableChange_b₂, inv_one, Units.val_one, one_pow, one_mul]
    field_simp
    ring
  have hc' : (C • V).c₄ = 0 := by rw [variableChange_c₄, hc, mul_zero]
  have delta_ne_zero_4 : (C • V).Δ = 0 := by rw [variableChange_Δ, hΔ, mul_zero]
  obtain ⟨h₄, h₆⟩ := weierstrass_a3_zero_c4_zero_delta_zero h2 h3 h_a3_zero hb2_applied hc' delta_ne_zero_4
  exact ⟨C, rfl, h_a3_zero, h₄, h₆, hb2_applied⟩

private theorem reducible_mod_p_all (V : WeierstrassCurve (ZMod p)) (hc : V.c₄ = 0)
    (hΔ : V.Δ = 0) : reducible_to_short_form V := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact reducible_mod_2 V hc hΔ
  rcases eq_or_ne p 3 with rfl | h3
  · exact reducible_mod_3 V hc hΔ
  have := (Fact.out : p.Prime).two_le
  exact reducible_mod_p_large (by omega) V hc hΔ

theorem singular_curve_reduction_step1_applied : singular_curve_reduction_step1 := by
  intro p _ W hΔ hc
  rw [padic_int_div_p_iff_zmod_zero_valuation_height_bounds_5] at hΔ hc
  obtain ⟨C, hu, h₃, h₄, h₆, h₂⟩ := reducible_mod_p_all (W.map PadicInt.toZMod)
    (by rwa [map_c₄]) (by rwa [map_Δ])
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.r
  obtain ⟨s, hs⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.s
  obtain ⟨t, ht⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) C.t
  have is_unit_preserved_under_ring_map : ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W).map PadicInt.toZMod =
      C • W.map PadicInt.toZMod := by
    rw [← map_variableChange]
    congr 1
    ext <;> simp [VariableChange.map, hu, hr, hs, ht]
  refine ⟨_, ⟨r, s, t, rfl⟩, ?_⟩
  simp only [p_divides_a3_a4_a6_b2, padic_int_div_p_iff_zmod_zero_valuation_height_bounds_5, ← map_a₃, ← map_a₄, ← map_a₆, ← map_b₂,
    is_unit_preserved_under_ring_map]
  exact ⟨h₃, h₄, h₆, h₂⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
