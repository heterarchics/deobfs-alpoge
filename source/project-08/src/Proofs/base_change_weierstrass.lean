module

public import Proofs.weierstrass_curve_j0

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem pow_le_pow_iff_le_valuation_height_bounds_5 {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
    (h : x ^ r ≤ y ^ r) : x ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr] at h
    exact absurd (le_zero_iff.mp h) (pow_ne_zero _ hx)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe] at h
  exact WithZero.coe_le_coe.mpr ((pow_le_pow_iff_left hr).mp h)

private theorem product_eq_one_in_with_zero {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem factorial_power_nonzero_valuation_height_bounds_5_3 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem power_series_lifting (h_intro_var_2_2 : integer_polynomial_approximation_valuation_height_bounds_5) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : modular_equation_condition (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, modular_equation_condition (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := h_intro_var_2_2 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (factorial_power_nonzero_valuation_height_bounds_5_3 L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (factorial_power_nonzero_valuation_height_bounds_5_3 L' n)]


private theorem primitive_root_lifting {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : cm_point_condition p j₀ u') :
    ∃ u : L, cm_point_condition p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have reduction_coordinate_height_dichotomy : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have bounded_integral_power_and_root : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, reduction_coordinate_height_dichotomy, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, coeff_mul_hull, h_theta_exists⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp bounded_integral_power_and_root with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, reduction_coordinate_height_dichotomy]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, reduction_coordinate_height_dichotomy]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have h_sum_squares_eq_p : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have kernel_nonzero : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_sum_squares_eq_p]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * coeff_mul_hull
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, coeff_mul_hull, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_proj_eq : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_theta_exists, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_proj_eq)]
    · exact div_ne_zero (pow_ne_zero _ kernel_nonzero) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have bounded_integral_power_and_root : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, coeff_mul_hull, h_theta_exists⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp bounded_integral_power_and_root with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have h_sum_squares_eq_p : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have kernel_nonzero : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← h_sum_squares_eq_p]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * coeff_mul_hull
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, coeff_mul_hull, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have h_proj_eq : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        h_theta_exists, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ h_proj_eq)]
    · exact div_ne_zero (pow_ne_zero _ kernel_nonzero) (pow_ne_zero _ hpL)


private theorem base_change_x_coord_preserved {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem base_change_p_torsion_preserved {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    modified_c4_invariant (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (modified_c4_invariant (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, base_change_x_coord_preserved]
  simp only [modified_c4_invariant, division_polynomial_product, weierstrass_cubic_polynomial, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem j_invariant_formula_diophantine_approximation_and_torsion {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : j_invariant_variant (W.baseChange K') = algebraMap K K' (j_invariant_variant W) := by
  simp [j_invariant_variant, WeierstrassCurve.baseChange]

private theorem j_invariant_variable_change_invariant {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : j_invariant_variant (C • W) = j_invariant_variant W := by
  simp only [j_invariant_variant, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem valuation_of_natural_le_one_valuation_height_bounds_5 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuation_six_p_eq_one_decompose {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (reduction_coordinate_height_dichotomy : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := valuation_of_natural_le_one_valuation_height_bounds_5 w 2
  have h3 := valuation_of_natural_le_one_valuation_height_bounds_5 w 3
  push_cast at h2 h3
  obtain ⟨e2, eval_rename_sum_inr_eq_aeval_map⟩ := product_eq_one_in_with_zero h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, reduction_coordinate_height_dichotomy])
  refine ⟨e2, eval_rename_sum_inr_eq_aeval_map, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, eval_rename_sum_inr_eq_aeval_map]
  simp

private theorem valuation_six_times_p_implies_six_and_p {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have reduction_coordinate_height_dichotomy := valuation_of_natural_le_one_valuation_height_bounds_5 w 6
  push_cast at reduction_coordinate_height_dichotomy
  exact product_eq_one_in_with_zero reduction_coordinate_height_dichotomy (valuation_of_natural_le_one_valuation_height_bounds_5 w p) (by rw [← map_mul, h])


private theorem exists_additive_equiv_x_coord_map (h_module : variable_change_x_scaling) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point ≃+ (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = j0_scaled_x j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have h_siegel_exists : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ h_siegel_exists, 0, 0, 0⟩
    have hC : C • weierstrass_curve_j0_t       1728 (0 : L) = weierstrass_curve_j0_t 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, weierstrass_curve_j0_t, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := h_module L (weierstrass_curve_j0_t 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, j0_scaled_x,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have h_last_4 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_siegel_exists : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at h_last_4; exact zero_ne_one h_last_4
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) h_siegel_exists, 0, 0, 0⟩
    have hC : C • weierstrass_curve_j0_t 0 (0      : L) = weierstrass_curve_j0_t 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, h_last_4, one_pow]
      ext <;> simp [C, weierstrass_curve_j0_t,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have comp_eq_2 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, h_last_4, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, comp_eq_2, inv_one]
      linear_combination 54 * hinv
    have key := h_module L (weierstrass_curve_j0_t  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, j0_scaled_x, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * h_last_4

private def main_approximation_statement_valuation_height_bounds_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point)
    (T : (weierstrass_curve_j0_t j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - j0_scaled_x j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), cm_point_condition p j₀ u ∧ modular_equation_condition (j₀ : L) u φ ∧
        w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (modified_c4_invariant (weierstrass_curve_j0_t j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀)) ≤
              w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) ^ μ



private theorem j_invariant_minus_j_zero_formula {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    j_invariant_variant (weierstrass_curve_j0_t j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [j_invariant_variant, weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [j_invariant_variant, weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem valuation_j_minus_j_zero_power {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (reduction_coordinate_height_dichotomy : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h_1728_ne_zero⟩ := valuation_six_p_eq_one_decompose w reduction_coordinate_height_dichotomy
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [j_invariant_minus_j_zero_formula j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h_1728_ne_zero, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h_1728_ne_zero, e0, map_pow]; simp

private def torsion_point_transfer_statement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point)
    (T : (weierstrass_curve_j0_t j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - j0_scaled_x j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = j0_scaled_x j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def approximation_from_torsion_transfer_statement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (weierstrass_curve_j0_t j₀ t₀).toAffine.Point)
    (P₀ : (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = j0_scaled_x j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), cm_point_condition p j₀ u ∧ modular_equation_condition (j₀ : L) u φ ∧
        w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (modified_c4_invariant (weierstrass_curve_j0_t j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀)) ≤
              w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) ^ μ


private theorem torsion_transfer_proved (h_module : variable_change_x_scaling) (h_last_2 : valuation_separation_of_torsion)
    (h_nonvanishing_frame : approximation_by_zero_torsion) : torsion_point_transfer_statement := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp p_ge_five hprime h_not_in_ideal_2 ht₀ hs h_nonvanishing_3 hT nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have sieve_bound : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, h_approx_bound_6⟩ := h_nonvanishing_frame L w j₀ t₀ p s T sieve_bound hp p_ge_five h_not_in_ideal_2 ht₀ hs h_nonvanishing_3 hT
  obtain ⟨e, he⟩ := exists_additive_equiv_x_coord_map h_module j₀ θ hθ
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
  set m := l % p with hm
  have hm0 : m ≠ 0 := by
    intro h
    exact intertwining_structured_decomposition_partition_3 (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have h_u_exists : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have h_root_subfield : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have h_nsmul_ne_zero : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have h_smul_zero_2 : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have p0_ne_zero : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have h_log_height_nonneg : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr p0_ne_zero
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    h_last_2 L w j₀ p s sieve_bound hp p_ge_five h_not_in_ideal_2 hs h_nonvanishing_3 (m • P₀) (e P₀) (h_smul_zero_2 m) hpQ h_nsmul_ne_zero
  have forall_x_y_in_l : ∀ x y : L,
      j0_scaled_x j₀ θ x - j0_scaled_x j₀ θ y = j0_scaled_x j₀ θ (x - y) := by
    intro x y; unfold j0_scaled_x; split_ifs <;> ring
  have valuation_scaled_le : ∀ z : L, w.valuation L (j0_scaled_x j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold j0_scaled_x
    split_ifs with h
    · rw [Valuation.map_neg]
    · have h_last_4 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have val_map_eq_theta : w.valuation L θ ≤ 1 := by
        refine pow_le_pow_iff_le_valuation_height_bounds_5 (r := 3) (by norm_num) ?_
        rw [← map_pow, h_last_4, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := h_approx_bound_6 m (Nat.pos_of_ne_zero hm0) hmp
    have eval_rename_sum_inr_eq_aeval_map : w.valuation L (j0_scaled_x j₀ θ (T.xRep 0) - j0_scaled_x j₀ θ (P₀.xRep 0)) < 1 := by
      rw [forall_x_y_in_l]
      exact lt_of_le_of_lt (valuation_scaled_le _) (by simpa using h_approx_bound_6 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - j0_scaled_x j₀ θ (T.xRep 0)) +
          (j0_scaled_x j₀ θ (T.xRep 0) - j0_scaled_x j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ p0_ne_zero, h_u_exists]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat) eval_rename_sum_inr_eq_aeval_map
    rwa [Valuation.map_neg]
  have h_comap_eq_2 : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep h_log_height_nonneg h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have build_W_prime_M_F_from_E : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, h_approx_bound_6 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [h_root_subfield, ← he P₀ p0_ne_zero]
    rcases h_comap_eq_2 with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (h_last_2 L w j₀ p s sieve_bound hp p_ge_five h_not_in_ideal_2 hs h_nonvanishing_3 (k • P₀) (k • P₀) (h_smul_zero_2 k) (h_smul_zero_2 k)
      (build_W_prime_M_F_from_E k hk hkp)).1
  · exact (h_last_2 L w j₀ p s sieve_bound hp p_ge_five h_not_in_ideal_2 hs h_nonvanishing_3 (k • P₀) (k • P₀) (h_smul_zero_2 k) (h_smul_zero_2 k)
      (build_W_prime_M_F_from_E k hk hkp)).2.1

private theorem approximation_from_transfer_proved (hDiv : division_polynomial_vanishing) (h_obtain_2 : laurent_series_lift_of_torsion)
    (h_order_weight : j_invariant_expansion) (hInt : integral_coefficients_of_phi) : approximation_from_torsion_transfer_statement := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp p_ge_five hprime h_not_in_ideal_2 ht₀ hT hP₀ h_rotation_invariant hk homogeneous_poly_deriv_at_zero
  obtain ⟨u, φ, hu, hφ, hcong⟩ := main_theorem_7 hDiv h_obtain_2 h_order_weight hInt L w j₀ a b l θ
    t₀ p T P₀ hp p_ge_five hprime h_not_in_ideal_2 ht₀ hT hP₀ h_rotation_invariant hk homogeneous_poly_deriv_at_zero
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [valuation_j_minus_j_zero_power w j₀ t₀ hj (valuation_six_times_p_implies_six_and_p w p h_not_in_ideal_2).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem main_approximation_proved (h_module : variable_change_x_scaling) (hDiv : division_polynomial_vanishing)
    (h_last_2 : valuation_separation_of_torsion) (h_nonvanishing_frame : approximation_by_zero_torsion) (h_obtain_2 : laurent_series_lift_of_torsion)
    (h_order_weight : j_invariant_expansion) (hInt : integral_coefficients_of_phi) : main_approximation_statement_valuation_height_bounds_5 := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp p_ge_five hprime h_not_in_ideal_2 ht₀ hs h_nonvanishing_3 hT nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨P₀, hP₀, h_rotation_invariant, hk, homogeneous_poly_deriv_at_zero⟩ :=
    torsion_transfer_proved h_module h_last_2 h_nonvanishing_frame L w j₀ a b l θ t₀ p s T hp p_ge_five hprime h_not_in_ideal_2 ht₀ hs h_nonvanishing_3 hT nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  exact approximation_from_transfer_proved hDiv h_obtain_2 h_order_weight hInt L w j₀ a b l θ t₀ p T P₀ hp p_ge_five hprime h_not_in_ideal_2 ht₀
    hT hP₀ h_rotation_invariant hk homogeneous_poly_deriv_at_zero

private theorem final_conclusion_proved (h_module : variable_change_x_scaling)
    (h_intro_var_2_2 : integer_polynomial_approximation_valuation_height_bounds_5) (hNF : existence_of_good_reduction_valuation_height_bounds_5) (qj_le_mu : invariant_under_variable_change_valuation_height_bounds_5_2)
    (h_eigenvalue : main_congruence_condition_valuation_height_bounds_5) (bounded_submodule_family : main_approximation_statement_valuation_height_bounds_5) : p_adic_approximation_statement_valuation_height_bounds_5 := by
  intro F L _ _ _ _ W p T w ξ hΔ hp p_ge_five hT hξ h_min_bound_2
  obtain ⟨j₀, a, b, l, θ, hprime, h_approx_bound_6, evaluate_at_infty⟩ := h_eigenvalue F L W p T w ξ hΔ hp p_ge_five hT hξ h_min_bound_2
  have sieve_bound : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨h_not_in_ideal_2, h_coeff_bound_7, -⟩ := h_min_bound_2
  obtain ⟨reduction_coordinate_height_dichotomy, -⟩ := valuation_six_times_p_implies_six_and_p w p h_not_in_ideal_2
  obtain ⟨-, -, h_1728_ne_zero⟩ := valuation_six_p_eq_one_decompose w reduction_coordinate_height_dichotomy
  have h_aeval_equality : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_s_lt_j_plus_l : j_invariant_variant (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := j_invariant_formula_diophantine_approximation_and_torsion W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : j_invariant_variant (W.baseChange L) = 0 := by simp [j_invariant_variant, h0]
    rw [this] at h_approx_bound_6
    norm_num [h_1728_ne_zero] at h_approx_bound_6
  have c6_ne_zero : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : j_invariant_variant (W.baseChange L) = 1728 := by
      rw [j_invariant_variant, div_eq_iff h_aeval_equality]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at h_approx_bound_6
    norm_num [h_1728_ne_zero] at h_approx_bound_6
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, complex_sign_to_zmod2, ht₀, hC, hs, h_nonvanishing_3⟩ :=
    hNF L (W.baseChange L) w j₀ p h_aeval_equality hp sieve_bound hc₄ c6_ne_zero reduction_coordinate_height_dichotomy (h_s_lt_j_plus_l ▸ h_coeff_bound_7) h_approx_bound_6
  obtain ⟨ε, hε⟩ := h_module L' ((W.baseChange L).baseChange L') C
  let bounded_degree_condition_witness_weighted_valuation : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have h_x_coord : bounded_degree_condition_witness_weighted_valuation.xRep 0 = algebraMap L L' (T.xRep 0) := base_change_x_coord_preserved (W.baseChange L) T
  have h_add_order_eq_p : addOrderOf bounded_degree_condition_witness_weighted_valuation = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm bounded_degree_condition_witness_weighted_valuation
  have h_aux_surj : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, h_x_coord]
  have torsion_pullback_tower : addOrderOf T' = p := by
    rw [← h_add_order_eq_p]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective bounded_degree_condition_witness_weighted_valuation
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := evaluate_at_infty L' w' r t₀ C ε T' hr complex_sign_to_zmod2 ht₀ hC hε h_aux_surj
  have val_eq_one_3 : w'.valuation L' (6 * p : L') = 1 := by
    have := complex_sign_to_zmod2 (6 * p : L)
    rw [h_not_in_ideal_2, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have h_last_component_12 : reduction_condition_p_j0 p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := bounded_submodule_family L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, h_valuation_implies_eq⟩ := key T' hp p_ge_five h_last_component_12 val_eq_one_3 ht₀ hs h_nonvanishing_3 torsion_pullback_tower nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_disc_ne_zero_3 : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr h_aeval_equality
  have left_kernel_of_one_minus_eps : j_invariant_variant (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (j_invariant_variant (W.baseChange L)) := by
    rw [j_invariant_variable_change_invariant, j_invariant_formula_diophantine_approximation_and_torsion]
  have hQ : modified_c4_invariant (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (modified_c4_invariant (W.baseChange L) p T) := by
    rw [qj_le_mu L' ((W.baseChange L).baseChange L') C ε p T' h_disc_ne_zero_3 hε hp torsion_pullback_tower]
    simp only [T', AddEquiv.apply_symm_apply]
    exact base_change_p_torsion_preserved (W.baseChange L) p T
  obtain ⟨u, hu, is_unit_preserved_under_ring_map, hu0⟩ := primitive_root_lifting p hp.ne_zero j₀ hξ hu'
  rw [← is_unit_preserved_under_ring_map] at hφ'
  obtain ⟨φ, hφ, h_poly_map⟩ := power_series_lifting h_intro_var_2_2 j₀ sieve_bound u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, h_approx_bound_6, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := h_valuation_implies_eq μ
    rw [← h_poly_map, coeff_map, complex_sign_to_zmod2] at c1
    exact pow_le_pow_iff_le_valuation_height_bounds_5 hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := h_valuation_implies_eq μ
    have h_sieve_bound_2 : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, left_kernel_of_one_minus_eps, ← h_poly_map, trunc_map, h_sieve_bound_2, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (j_invariant_variant (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, complex_sign_to_zmod2, complex_sign_to_zmod2, ← pow_mul, mul_comm, pow_mul] at c2
    exact pow_le_pow_iff_le_valuation_height_bounds_5 hr.ne' c2

theorem modular_form_long_implication_chain : long_implication_chain_for_p_adic_approximation :=
  fun h_module h_intro_var_2_2 hNF qj_le_mu h_eigenvalue hDiv h_last_2 h_nonvanishing_frame h_obtain_2 h_order_weight hInt =>
    final_conclusion_proved h_module h_intro_var_2_2 hNF qj_le_mu h_eigenvalue
      (main_approximation_proved h_module hDiv h_last_2 h_nonvanishing_frame h_obtain_2 h_order_weight hInt)

end valuation_height_bounds_4
