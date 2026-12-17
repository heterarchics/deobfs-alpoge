module

public import Proofs.height_discriminant_bounds_3
public import Mathlib.NumberTheory.Height.NumberField

public section

namespace valuation_height_bounds_4

open Real Filter Topology Height WeierstrassCurve WeierstrassCurve.Affine

private lemma map_homogeneity (A B : ℤ) (t : ℚ) (v : Fin 2 → ℚ) :
    duplication_map A B (t • v) = t ^ 4 • duplication_map A B v := by
  ext i; fin_cases i <;> simp [duplication_map] <;> ring

private lemma coe_int_to_rat_commutes {R : Type} [CommRing R] (A B : ℤ) (u : Fin 2 → ℤ) :
    duplication_map A B (fun i ↦ (u i : R)) = fun i ↦ ((duplication_map A B u i : ℤ) : R) := by
  ext i; fin_cases i <;> simp [duplication_map]

private lemma sup_norm_eq_real_norm (w : Fin 2 → ℤ) :
    (((⨆ i, |w i|) : ℤ) : ℝ) = ‖fun i ↦ (w i : ℝ)‖ := by
  have h1 : (⨆ i, |w i|) = max |w 0| |w 1| := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · exact Finite.le_ciSup_of_le 0 le_rfl
    · exact Finite.le_ciSup_of_le 1 le_rfl
  have h2 : ‖fun i ↦ (w i : ℝ)‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 1
  rw [h1, h2]
  push_cast
  rfl

private lemma log_height_integer_vector (u : Fin 2 → ℤ) (hu : Int.gcd (u 0) (u 1) ≠ 0) :
    logHeight (fun i ↦ (u i : ℚ)) =
      Real.log ‖fun i ↦ (u i : ℝ)‖ - Real.log (Int.gcd (u 0) (u 1)) := by
  set g := Int.gcd (u 0) (u 1)
  have pow_g_plus_one_pos : 0 < g := Nat.pos_of_ne_zero hu
  set w : Fin 2 → ℤ := fun i ↦ u i / g
  have huw : ∀ i, u i = g * w i := by
    intro i; fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hw1 : Int.gcd (w 0) (w 1) = 1 := Int.gcd_div_gcd_div_gcd pow_g_plus_one_pos
  have h_gcd_eq_one : Finset.univ.gcd w = 1 := by
    have : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [this]
    simp only [Finset.univ_fin2, Finset.gcd_insert, Finset.gcd_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [(normalize_associated (w 1)).gcd_eq_right (w 0), ← Int.coe_gcd, hw1, Nat.cast_one]
  have w_ne_zero : (fun i ↦ (w i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hw1
    simp at hw1
  have hq : (fun i ↦ (u i : ℚ)) = (g : ℚ) • fun i ↦ (w i : ℚ) := by
    ext i; simp [huw i]
  have hr : (fun i ↦ (u i : ℝ)) = (g : ℝ) • fun i ↦ (w i : ℝ) := by
    ext i; simp [huw i]
  have hg0 : (g : ℚ) ≠ 0 := by positivity
  rw [hq, logHeight_smul_eq_logHeight _ hg0,
    show (fun i ↦ (w i : ℚ)) = ((↑) : ℤ → ℚ) ∘ w from rfl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one h_gcd_eq_one, sup_norm_eq_real_norm, hr, norm_smul,
    Real.norm_natCast, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr w_ne_zero)]
  ring

private lemma exists_coprime_rational_rep {A B : ℤ} (P : elliptic_curve_points_type A B) :
    ∃ (u : Fin 2 → ℤ) (t : ℚ), t ≠ 0 ∧ IsCoprime (u 0) (u 1) ∧
      P.xRep = t • fun i ↦ (u i : ℚ) := by
  cases P with
  | zero =>
    refine ⟨![1, 0], 1, one_ne_zero, by simpa using isCoprime_one_left, ?_⟩
    ext i; fin_cases i <;> simp [Point.xRep]
  | some x y h =>
    refine ⟨![x.num, x.den], (x.den : ℚ)⁻¹, by simp [x.den_nz], ?_, ?_⟩
    · simpa using Rat.isCoprime_num_den x
    · ext i; fin_cases i
      · simp [Point.xRep, inv_mul_eq_div, Rat.num_div_den]
      · simp [Point.xRep, x.den_nz]

private lemma log_divisor_bound {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) {g : ℕ}
    (hg : (g : ℤ) ∣ 4 * elliptic_curve_discriminant A B) :
    0 ≤ Real.log g ∧ Real.log g ≤ 8 * log_height_bound_valuation_height_bounds_5_3 A B := by
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have h_extra_34 : |(A : ℝ) ^ 3| ≤ M := by
    rw [abs_pow]; exact (le_max_left _ _).trans (le_max_left _ _)
  have b_mul_m_eq_one : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have left_kernel_of_one_minus_eps : log_height_bound_valuation_height_bounds_5_3 A B = Real.log M := rfl
  have h_log_two_nonneg : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have log_109_le_log_128 : Real.log ((2 : ℝ) ^ 7) = 7 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have log_124_bound : Real.log 124 ≤ 7 * Real.log 2 := by
    rw [← log_109_le_log_128]; exact Real.log_le_log (by norm_num) (by norm_num)
  have h_proximity_bound : 4 * elliptic_curve_discriminant A B ≠ 0 := mul_ne_zero (by norm_num) hD
  have h_valuation_bound : g ≤ (4 * elliptic_curve_discriminant A B).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr h_proximity_bound) (Int.ofNat_dvd_left.mp hg)
  have h_g_le_n_2 : (g : ℝ) ≤ |((4 * elliptic_curve_discriminant A B : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h_valuation_bound
  have coproduct_pair_prop : |((4 * elliptic_curve_discriminant A B : ℤ) : ℝ)| ≤ 124 * M := by
    have h3 := abs_le.mp h_extra_34
    have hB0 : 0 ≤ (B : ℝ) ^ 2 := sq_nonneg _
    rw [abs_le]
    simp only [elliptic_curve_discriminant]
    push_cast
    constructor <;> nlinarith
  refine ⟨Real.log_natCast_nonneg g, ?_⟩
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, left_kernel_of_one_minus_eps]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have hle : Real.log g ≤ Real.log (124 * M) :=
      Real.log_le_log (by exact_mod_cast hpos) (h_g_le_n_2.trans coproduct_pair_prop)
    rw [Real.log_mul (by norm_num) (by linarith)] at hle
    rw [left_kernel_of_one_minus_eps]
    linarith

private lemma doubling_height_error_bound (hF : doubling_proportional_to_map) (h_intro_59 : duplication_gcd_divisibility) {C₀ : ℝ}
    (hC₀ : ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
      |Real.log ‖duplication_map A B v‖ - 4 * Real.log ‖v‖| ≤ C₀ * log_height_bound_valuation_height_bounds_5_3 A B)
    {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) (P : elliptic_curve_points_type A B) :
    |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ (C₀ + 8) * log_height_bound_valuation_height_bounds_5_3 A B := by
  obtain ⟨u, t, ht, hcop, hP⟩ := exists_coprime_rational_rep P
  obtain ⟨s, hs, two_p_ne_zero⟩ := hF A B hD P
  have hg1 : Int.gcd (u 0) (u 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hu : Int.gcd (u 0) (u 1) ≠ 0 := by omega
  have hgd : (Int.gcd (duplication_map A B u 0) (duplication_map A B u 1) : ℤ) ∣ 4 * elliptic_curve_discriminant A B := by
    have h := h_intro_59 A B hD (u 0) (u 1) hcop
    have hu2 : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    rwa [hu2] at h
  have hg0 : Int.gcd (duplication_map A B u 0) (duplication_map A B u 1) ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hgd
    exact mul_ne_zero (by norm_num) hD hgd
  have hP' : P.naiveHeight = Real.log ‖fun i ↦ (u i : ℝ)‖ := by
    rw [Point.naiveHeight_eq_logHeight, hP, logHeight_smul_eq_logHeight _ ht,
      log_height_integer_vector u hu, hg1, Nat.cast_one, Real.log_one, sub_zero]
  have h_naive_height_eq : (2 • P).naiveHeight = Real.log ‖duplication_map A B (fun i ↦ (u i : ℝ))‖ -
      Real.log (Int.gcd (duplication_map A B u 0) (duplication_map A B u 1)) := by
    rw [Point.naiveHeight_eq_logHeight, two_p_ne_zero, logHeight_smul_eq_logHeight _ hs, hP, map_homogeneity,
      logHeight_smul_eq_logHeight _ (pow_ne_zero 4 ht), coe_int_to_rat_commutes,
      log_height_integer_vector _ hg0, coe_int_to_rat_commutes]
  have boolean_component_weight : (fun i ↦ (u i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hg1
    simp at hg1
  have nonvanishing_log_representation := abs_le.mp (hC₀ A B hD _ boolean_component_weight)
  obtain ⟨h_last_bound, h_ten_pow_le⟩ := log_divisor_bound hD hgd
  rw [h_naive_height_eq, hP', abs_le, add_mul]
  constructor <;> linarith

theorem main_implication_chain_2 : main_implication_chain_1_valuation_height_bounds_5_2 := by
  intro h_intro_83 hF h_intro_59 h_log_inequality A B hD P
  set K := ((base_exponent_fifteen : ℝ) + 8) * log_height_bound_valuation_height_bounds_5_3 A B with hK
  have reduce_polynomial_identity_to_S : ∀ Q : elliptic_curve_points_type A B, |(2 • Q).naiveHeight - 4 * Q.naiveHeight| ≤ K :=
    fun Q ↦ doubling_height_error_bound hF h_intro_59 h_log_inequality hD Q
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (reduce_polynomial_identity_to_S 0)
  have hb : ∀ m : ℕ, |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| ≤
      K / 3 * (1 - 1 / 4 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have aeval_homogeneous_scaling_span_integrality_transcendence : (2 ^ (m + 1)) • P = 2 • ((2 ^ m) • P) := by rw [pow_succ', mul_smul]
      have h4 : (0 : ℝ) < 4 ^ m := by positivity
      have hdiff : ((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
          ((2 ^ m) • P).naiveHeight / 4 ^ m =
          ((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
            4 ^ (m + 1) := by
        rw [aeval_homogeneous_scaling_span_integrality_transcendence]; field_simp; ring
      have hq : |((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
          4 ^ (m + 1)| ≤ K / 4 ^ (m + 1) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (m + 1))]
        exact div_le_div_of_nonneg_right (reduce_polynomial_identity_to_S _) (by positivity)
      calc |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) - P.naiveHeight|
          ≤ |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
              ((2 ^ m) • P).naiveHeight / 4 ^ m| +
            |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| := abs_sub_le _ _ _
        _ ≤ K / 4 ^ (m + 1) + K / 3 * (1 - 1 / 4 ^ m) := by rw [hdiff]; exact add_le_add hq ih
        _ = K / 3 * (1 - 1 / 4 ^ (m + 1)) := by rw [pow_succ]; field_simp; ring
  have ht : Tendsto (fun m : ℕ ↦ |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight|) atTop
      (𝓝 |canonical_height_valuation_height_bounds_5_3 P - P.naiveHeight|) := ((h_intro_83 A B hD P).sub_const _).abs
  have hfin : |canonical_height_valuation_height_bounds_5_3 P - P.naiveHeight| ≤ K / 3 :=
    le_of_tendsto' ht fun m ↦
      (hb m).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have h_pow_le_3 : (base_exponent_fifteen : ℝ) = 15 := by norm_num [base_exponent_fifteen]
  have z_sub_x_ne_zero : (base_exponent_eight : ℝ) = 8 := by norm_num [base_exponent_eight]
  rw [hK, h_pow_le_3] at hfin hK0
  rw [z_sub_x_ne_zero]
  have left_kernel_of_one_minus_eps : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B := by linarith
  linarith

end valuation_height_bounds_4
