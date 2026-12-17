module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries WeierstrassCurve

variable {K : Type} [Field K]

theorem discriminant_nonzero_special_j [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    (weierstrass_curve_j0_t j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    norm_num [weierstrass_curve_j0_t, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem j_invariant_roundtrip [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    j_invariant_variant (weierstrass_curve_j0_t j₀ (0 : K)) = j₀ := by
  rcases hj with rfl | rfl <;>
    norm_num [j_invariant_variant, weierstrass_curve_j0_t, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem c4_nonzero_when_j_1728 [CharZero K] {j₀ : ℤ} (hj : j₀ = 1728) :
    (weierstrass_curve_j0_t j₀ (0 : K)).c₄ ≠ 0 := by
  subst hj
  norm_num [weierstrass_curve_j0_t, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem c6_nonzero_when_j_0 [CharZero K] {j₀ : ℤ} (hj : j₀ = 0) :
    (weierstrass_curve_j0_t j₀ (0 : K)).c₆ ≠ 0 := by
  subst hj
  norm_num [weierstrass_curve_j0_t, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]

theorem variable_change_fixes_special_curve {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (ζ : Kˣ)
    (h4 : j₀ = 1728 → (ζ : K) ^ 4 = 1) (reduction_coordinate_height_dichotomy : j₀ = 0 → (ζ : K) ^ 6 = 1) :
    ({ u := ζ, r := 0, s := 0, t := 0 } : VariableChange K) • weierstrass_curve_j0_t j₀ (0 : K) =
      weierstrass_curve_j0_t j₀ 0 := by
  rcases hj with rfl | rfl
  · rw [variableChange_def]
    simp only [weierstrass_curve_j0_t]
    norm_num [reduction_coordinate_height_dichotomy rfl]
  · rw [variableChange_def]
    simp only [weierstrass_curve_j0_t]
    norm_num [h4 rfl]

private noncomputable def cyclotomic_power_series (k : ℕ) : K⟦X⟧ := mk fun n => if k ∣ n then 1 else 0

private theorem cyclotomic_series_times_one_minus_xk (k : ℕ) (hk : 0 < k) :
    cyclotomic_power_series (K := K) k * (1 - X ^ k) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', cyclotomic_power_series, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.mpr hk]
  · have hn' : n ≠ 0 := hn.ne'
    simp only [hn', ↓reduceIte, coeff_mk]
    by_cases main_result_q_submodule_and_formal_series : k ≤ n
    · have hiff : k ∣ n - k ↔ k ∣ n := by
        constructor
        · intro h
          have h' := Nat.dvd_add h (dvd_refl k)
          rwa [Nat.sub_add_cancel main_result_q_submodule_and_formal_series] at h'
        · intro h
          exact Nat.dvd_sub h (dvd_refl k)
      simp [main_result_q_submodule_and_formal_series, hiff]
    · have hd : ¬ k ∣ n := fun h => main_result_q_submodule_and_formal_series (Nat.le_of_dvd hn h)
      simp [main_result_q_submodule_and_formal_series, hd]

theorem j_invariant_expansion_special [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ U : K⟦X⟧, j_invariant_variant (weierstrass_curve_j0_t j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀ =
        HahnSeries.ofPowerSeries ℤ K (X ^ (if j₀ = 1728 then 2 else 3) * U) ∧
      constantCoeff U = (if j₀ = 1728 then 1728 else -1728) ∧ ∀ n, ∃ z : ℤ, coeff n U = z := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  set t : LaurentSeries K := HahnSeries.single 1 1 with ht
  have hX : HahnSeries.ofPowerSeries ℤ K X = t := HahnSeries.ofPowerSeries_X
  have key : ∀ k : ℕ, 0 < k →
      HahnSeries.ofPowerSeries ℤ K (cyclotomic_power_series k) * (1 - t ^ k) = 1 := fun k hk => by
    rw [← hX, ← map_pow, ← map_one (HahnSeries.ofPowerSeries ℤ K), ← map_sub, ← map_mul,
      cyclotomic_series_times_one_minus_xk k hk, map_one]
  have hcoeff : ∀ (k : ℕ) (c : ℤ) (n : ℕ),
      ∃ z : ℤ, coeff n (PowerSeries.C (c : K) * cyclotomic_power_series (K := K) k) = (z : K) :=
    fun k c n => by
    refine ⟨c * (if k ∣ n then 1 else 0), ?_⟩
    rw [PowerSeries.coeff_C_mul, cyclotomic_power_series, coeff_mk]
    split_ifs <;> push_cast <;> ring
  rcases hj with rfl | rfl
  · have h0 : (0 : ℤ) ≠ 1728 := by norm_num
    simp only [h0, ↓reduceIte]
    refine ⟨PowerSeries.C ((-1728 : ℤ) : K) * cyclotomic_power_series 3, ?_, by simp [cyclotomic_power_series],
      hcoeff 3 (-1728)⟩
    have hA1 := key 3 (by norm_num)
    set A := HahnSeries.ofPowerSeries ℤ K (cyclotomic_power_series 3)
    have height_eq_one_when_in_ring : (1 - t ^ 3) ≠ 0 := right_ne_zero_of_mul (hA1.symm ▸ one_ne_zero)
    rw [map_mul, map_mul, map_pow, hX, HahnSeries.ofPowerSeries_C]
    have hΔ : (weierstrass_curve_j0_t (0 : ℤ) t).Δ = -1259712 * (1 - t ^ 3) := by
      simp only [weierstrass_curve_j0_t, h0, ↓reduceIte]
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h_ne_zero_right : (weierstrass_curve_j0_t (0 : ℤ) t).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (by norm_num) height_eq_one_when_in_ring
    have h_c_sq_bound : (weierstrass_curve_j0_t (0 : ℤ) t).c₄ = 1296 * t := by
      simp only [weierstrass_curve_j0_t, h0, ↓reduceIte]
      norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hC : HahnSeries.C (((-1728 : ℤ) : K)) = (-1728 : LaurentSeries K) := by
      push_cast; rw [map_neg, map_ofNat]
    rw [j_invariant_variant, hC, sub_eq_iff_eq_add, div_eq_iff h_ne_zero_right, hΔ, h_c_sq_bound]
    push_cast
    linear_combination (-(1259712 * 1728) * t ^ 3) * hA1
  · simp only [↓reduceIte]
    refine ⟨PowerSeries.C ((1728 : ℤ) : K) * cyclotomic_power_series 2, ?_, by simp [cyclotomic_power_series], hcoeff 2 1728⟩
    have hA1 := key 2 (by norm_num)
    set A := HahnSeries.ofPowerSeries ℤ K (cyclotomic_power_series 2)
    have height_eq_one_when_in_ring : (1 - t ^ 2) ≠ 0 := right_ne_zero_of_mul (hA1.symm ▸ one_ne_zero)
    rw [map_mul, map_mul, map_pow, hX, HahnSeries.ofPowerSeries_C]
    have hΔ : (weierstrass_curve_j0_t (1728 : ℤ) t).Δ = 1259712 * (1 - t ^ 2) := by
      simp only [weierstrass_curve_j0_t, ↓reduceIte]
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h_ne_zero_right : (weierstrass_curve_j0_t (1728 : ℤ) t).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (by norm_num) height_eq_one_when_in_ring
    have h_c_sq_bound : (weierstrass_curve_j0_t (1728 : ℤ) t).c₄ = 1296 := by
      simp only [weierstrass_curve_j0_t, ↓reduceIte]
      norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    have hC : HahnSeries.C (((1728 : ℤ) : K)) = (1728 : LaurentSeries K) := by
      push_cast; rw [map_ofNat]
    rw [j_invariant_variant, hC, sub_eq_iff_eq_add, div_eq_iff h_ne_zero_right, hΔ, h_c_sq_bound]
    push_cast
    linear_combination (-(1259712 * 1728) * t ^ 2) * hA1

open Classical in
theorem torsion_point_order_special [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    (P : (weierstrass_curve_j0_t j₀ (0 : K)).toAffine.Point) (hP : P ≠ 0) (hx : P.xRep 0 = 0) :
    (if j₀ = 1728 then 2 else 3) • P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  subst hx
  have heq := h.1
  rw [Affine.equation_iff] at heq
  rcases hj with rfl | rfl
  · have h0 : (0 : ℤ) ≠ 1728 := by norm_num
    simp only [weierstrass_curve_j0_t, h0, ↓reduceIte] at heq
    have hy : y ≠ (weierstrass_curve_j0_t (0 : ℤ)  (0 : K)).toAffine.negY 0 y := by
      simp only [Affine.negY, weierstrass_curve_j0_t, h0, ↓reduceIte]
      intro h'
      have hy0 : y = 0 := by linear_combination h' / 2
      subst hy0
      norm_num at heq
    have h2 : Affine.Point.some 0 y h + Affine.Point.some 0 y h = -Affine.Point.some 0 y h := by
      rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq]
      have hs : (weierstrass_curve_j0_t (0 : ℤ) (0 : K)).toAffine.slope 0 0 y y = 0 := by
        rw [Affine.slope_of_Y_ne rfl hy]
        simp [weierstrass_curve_j0_t]
      constructor
      · rw [Affine.addX, hs]; simp [weierstrass_curve_j0_t]
      · rw [Affine.addY, Affine.negAddY, Affine.addX, hs]
        simp [Affine.negY, weierstrass_curve_j0_t]
    simp only [h0, ↓reduceIte]
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul, h2, neg_add_cancel]
  · simp only [weierstrass_curve_j0_t, ↓reduceIte] at heq
    have hy0 : y = 0 := by
      have hy2 : y ^ 2 = 0 := by linear_combination heq
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
    subst hy0
    simp only [↓reduceIte]
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, weierstrass_curve_j0_t])

end valuation_height_bounds_4
