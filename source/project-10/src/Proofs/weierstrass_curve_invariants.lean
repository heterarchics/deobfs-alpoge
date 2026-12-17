module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

private theorem invariant_under_variable_change_weierstrass_curve_modular_arithmetic (C : VariableChange ℚ) (W : WeierstrassCurve ℚ) :
    iso_class_mk (C • W) = iso_class_mk W :=
  Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit W C))

private theorem invariant_under_scaling_weierstrass_curve_modular_arithmetic (a b : ℚ) {d : ℚ} (hd : d ≠ 0) :
    iso_class_mk ⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ = iso_class_mk ⟨0, 0, 0, a, b⟩ := by
  have h : (⟨Units.mk0 d hd, 0, 0, 0⟩ : VariableChange ℚ) •
      (⟨0, 0, 0, d ^ 4 * a, d ^ 6 * b⟩ : WeierstrassCurve ℚ) = ⟨0, 0, 0, a, b⟩ := by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;> field_simp
  rw [← h, invariant_under_variable_change_weierstrass_curve_modular_arithmetic]

private theorem weierstrass_curve_delta_formula (a b : ℚ) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℚ).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

private theorem exists_minimal_j_invariant (A B : ℤ) (h : elliptic_curve_discriminant A B ≠ 0) :
    ∃ A' B' : ℤ, no_high_power_divisibility A' B' ∧ elliptic_curve_discriminant A' B' ≠ 0 ∧
      iso_class_mk (weierstrass_curve_from_int A' B') = iso_class_mk (weierstrass_curve_from_int A B) := by
  induction hn : (elliptic_curve_discriminant A B).natAbs using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
  by_cases hr : no_high_power_divisibility A B
  · exact ⟨A, B, hr, h, rfl⟩
  simp only [no_high_power_divisibility, not_forall, not_not] at hr
  obtain ⟨p, hp, ⟨A', rfl⟩, ⟨B', rfl⟩⟩ := hr
  have hdisc : elliptic_curve_discriminant (p ^ 4 * A') (p ^ 6 * B') = p ^ 12 * elliptic_curve_discriminant A' B' := by
    simp only [elliptic_curve_discriminant]
    ring
  have h' : elliptic_curve_discriminant A' B' ≠ 0 := fun h0 ↦ h (by rw [hdisc, h0, mul_zero])
  have hlt : (elliptic_curve_discriminant A' B').natAbs < n := by
    rw [← hn, hdisc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_left (Int.natAbs_pos.2 h') (Nat.one_lt_pow (by norm_num) hp.one_lt)
  obtain ⟨A'', B'', hr, hd, hc⟩ := ih _ hlt A' B' h' rfl
  refine ⟨A'', B'', hr, hd, hc.trans ?_⟩
  have homogeneous_scaling_identity := invariant_under_scaling_weierstrass_curve_modular_arithmetic (A' : ℚ) (B' : ℚ) (d := (p : ℚ)) (by exact_mod_cast hp.ne_zero)
  simpa [weierstrass_curve_from_int] using homogeneous_scaling_identity.symm

theorem elliptic_curve_surjectivity : surjectivity_of_integer_pair_map := by
  intro E hE
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let : Invertible (3 : ℚ) := invertibleOfNonzero three_ne_zero
  obtain ⟨C, hC⟩ := E.exists_variableChange_isShortNF
  set a := (C • E).a₄
  set b := (C • E).a₆
  have hW : C • E = ⟨0, 0, 0, a, b⟩ := by
    ext
    exacts [hC.a₁, hC.a₂, hC.a₃, rfl, rfl]
  have hab : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔ := variableChange_Δ (W := E) (C := C)
    rw [hW, weierstrass_curve_delta_formula] at hΔ
    intro h0
    rw [h0, mul_zero, eq_comm] at hΔ
    exact hE ((mul_eq_zero.1 hΔ).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  set d : ℚ := a.den * b.den with hd
  have moller_character_formula : d ≠ 0 := by positivity
  have hA : ((a.num * a.den ^ 3 * b.den ^ 4 : ℤ) : ℚ) = d ^ 4 * a := by
    have ha : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    push_cast
    rw [ha, hd]
    ring
  have hB : ((b.num * b.den ^ 5 * a.den ^ 6 : ℤ) : ℚ) = d ^ 6 * b := by
    have hb : (b.num : ℚ) = b * b.den := (Rat.mul_den_eq_num b).symm
    push_cast
    rw [hb, hd]
    ring
  set A := a.num * a.den ^ 3 * b.den ^ 4
  set B := b.num * b.den ^ 5 * a.den ^ 6
  have hAB : elliptic_curve_discriminant A B ≠ 0 := by
    have : (elliptic_curve_discriminant A B : ℚ) = d ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [elliptic_curve_discriminant]
      push_cast
      rw [hA, hB]
      ring
    exact_mod_cast this ▸ mul_ne_zero (pow_ne_zero _ moller_character_formula) hab
  obtain ⟨A', B', hr, hd', hc⟩ := exists_minimal_j_invariant A B hAB
  refine ⟨A', B', hr, hd', hc.trans ?_⟩
  rw [← invariant_under_variable_change_weierstrass_curve_modular_arithmetic C E, hW, ← invariant_under_scaling_weierstrass_curve_modular_arithmetic a b moller_character_formula, ← hA, ← hB]
  rfl

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
