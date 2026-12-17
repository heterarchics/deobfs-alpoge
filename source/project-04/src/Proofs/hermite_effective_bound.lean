module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma hermite_bound_exponential (D : ℕ) (hD : 1 ≤ D) :
    (2 : ℝ) ^ NumberField.hermiteTheorem.rankOfDiscrBdd D ≤ 2 + 9 / 4 * D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set n := Nat.floor (Real.log ((9 / 4 : ℝ) * D) / Real.log (3 * π / 4)) with hn
  have h_log_pos : 0 ≤ Real.log ((9 / 4 : ℝ) * D) := Real.log_nonneg (by linarith)
  have h2 : Real.log 2 ≤ Real.log (3 * π / 4) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ^ n ≤ 9 / 4 * D := by
    have hq : 0 ≤ Real.log ((9 / 4 : ℝ) * D) / Real.log (3 * π / 4) :=
      div_nonneg h_log_pos (by linarith)
    have h1 : (n : ℝ) ≤ Real.log ((9 / 4 : ℝ) * D) / Real.log 2 :=
      (Nat.floor_le hq).trans (div_le_div_of_nonneg_left h_log_pos linear_le_tower h2)
    have h3 : Real.log ((2 : ℝ) ^ n) ≤ Real.log ((9 / 4 : ℝ) * D) := by
      rw [Real.log_pow]
      exact (le_div_iff₀ linear_le_tower).mp h1
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
  show (2 : ℝ) ^ max 1 n ≤ 2 + 9 / 4 * D
  rcases le_total 1 n with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h, pow_one]
    have : (0 : ℝ) ≤ D := by positivity
    linarith

private lemma hermite_bound_sqrt_lower_and_upper (D : ℕ) (hD : 1 ≤ D) :
    1 ≤ hermite_bound_sqrt D ∧ hermite_bound_sqrt D ≤ 7 * (D : ℝ) ^ 2 := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hr := hermite_bound_exponential D hD
  have hsq : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  set b : ℝ := (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) with hb
  have hb' : b = Real.sqrt D * 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D + 1 := by
    simp [hb, NumberField.hermiteTheorem.boundOfDiscBdd]
  have corollary_Q : 0 ≤ b := by rw [hb']; positivity
  have h_deform_prop : b ≤ 6 * (D : ℝ) ^ 2 := by
    rw [hb']
    have h0 : (0 : ℝ) ≤ 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D := by positivity
    calc Real.sqrt D * 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D + 1
        ≤ D * (2 + 9 / 4 * D) + 1 := by gcongr
      _ ≤ 6 * (D : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold hermite_bound_sqrt
    rw [← hb]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · unfold hermite_bound_sqrt
    rw [← hb]
    calc Real.sqrt (1 + b ^ 2) ≤ 1 + b := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      _ ≤ 7 * (D : ℝ) ^ 2 := by nlinarith

theorem non_cm_effective_bound_upper_inequality (d D : ℕ) (h : ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h) :
    (bound_exponential d (8 * d * (h + 9) + d ^ 2 * Real.log (2 * hermite_bound_sqrt D))
      (hermite_bound_sqrt D) : ℝ) ≤ non_cm_effective_bound d D h := by
  obtain ⟨hB1, h_p_adic_completion⟩ := hermite_bound_sqrt_lower_and_upper D hD
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  generalize hermite_bound_sqrt D = B at hB1 h_p_adic_completion ⊢
  set a : ℝ := h + 1 with ha
  have imaginary_part_inequality : 1 ≤ a := by linarith
  have h_log_nonneg_14 : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have nonvanishing_log_representation : Real.log (2 * B) ≤ 14 * (D : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * B by linarith)
    linarith
  set S : ℝ := 8 * d * (h + 9) + d ^ 2 * Real.log (2 * B) with hS
  have hS0 : 0 ≤ S := by positivity
  have h_s_le_bound : S ≤ 86 * ((d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a) := by
    have iterated_deriv_eq : (d : ℝ) ≤ (d : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) * (D : ℝ) ^ 2 := by nlinarith
      nlinarith
    have e1 : 8 * (d : ℝ) * (h + 9) ≤ 72 * ((d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a) := by
      have : 8 * (d : ℝ) * (h + 9) ≤ 72 * ((d : ℝ) * a) := by nlinarith
      have : (d : ℝ) * a ≤ (d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a := mul_le_mul_of_nonneg_right iterated_deriv_eq (by linarith)
      linarith
    have e2 : (d : ℝ) ^ 2 * Real.log (2 * B) ≤ 14 * ((d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a) := by
      have : (d : ℝ) ^ 2 * Real.log (2 * B) ≤ (d : ℝ) ^ 2 * (14 * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      have : (d : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a := le_mul_of_one_le_right (by positivity) imaginary_part_inequality
      nlinarith
    linarith
  set P : ℝ := (d : ℝ) ^ 5 * (D : ℝ) ^ 4 * a ^ 2 with hP
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ hd'
    have : (1 : ℝ) ≤ (D : ℝ) ^ 4 := one_le_pow₀ hD'
    have : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ imaginary_part_inequality
    rw [hP]; nlinarith [mul_le_mul this (le_refl ((D : ℝ) ^ 4)) (by norm_num) (by positivity)]
  have hS2 : 1000 * (d : ℝ) * S ^ 2 ≤ 7396000 * P := by
    have : S ^ 2 ≤ (86 * ((d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a)) ^ 2 := pow_le_pow_left₀ hS0 h_s_le_bound 2
    have : 1000 * (d : ℝ) * S ^ 2 ≤ 1000 * (d : ℝ) * (86 * ((d : ℝ) ^ 2 * (D : ℝ) ^ 2 * a)) ^ 2 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    rw [hP]; nlinarith
  have h_matrix_action : 2 * B + 1 ≤ 15 * P := by
    have : (D : ℝ) ^ 2 ≤ P := by
      rw [hP]
      calc (D : ℝ) ^ 2 = 1 * (D : ℝ) ^ 2 * 1 * 1 := by ring
        _ ≤ (d : ℝ) ^ 5 * (D : ℝ) ^ 2 * (D : ℝ) ^ 2 * a ^ 2 := by
          gcongr
          · exact one_le_pow₀ hd'
          · exact one_le_pow₀ hD'
          · exact one_le_pow₀ imaginary_part_inequality
        _ = (d : ℝ) ^ 5 * (D : ℝ) ^ 4 * a ^ 2 := by ring
    nlinarith
  set X : ℝ := 10 ^ 12 * (d : ℝ) ^ 5 * 2 ^ d * D * (h + 1) ^ 2 with hX
  have h_log_height_nonneg_3 : 0 ≤ X := by positivity
  have gauss_theta_witness : 10 ^ 8 * P ≤ X ^ 4 := by
    have e : X ^ 4 = 10 ^ 48 * ((d : ℝ) ^ 20 * ((2 : ℝ) ^ d) ^ 4 * (D : ℝ) ^ 4 * a ^ 8) := by
      rw [hX, ha]; ring
    rw [e, hP]
    have h1 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 20 := pow_le_pow_right₀ hd' (by norm_num)
    have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ d) ^ 4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h3 : a ^ 2 ≤ a ^ 8 := pow_le_pow_right₀ imaginary_part_inequality (by norm_num)
    have h4 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 20 * ((2 : ℝ) ^ d) ^ 4 :=
      h1.trans (le_mul_of_one_le_right (by positivity) h2)
    have h5 : (d : ℝ) ^ 5 * (D : ℝ) ^ 4 * a ^ 2 ≤ (d : ℝ) ^ 20 * ((2 : ℝ) ^ d) ^ 4 * (D : ℝ) ^ 4 * a ^ 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h4 (by positivity)) h3 (by positivity) (by positivity)
    exact mul_le_mul (by norm_num) h5 (by positivity) (by norm_num)
  have hy0 : 0 ≤ 1000 * (d : ℝ) * S ^ 2 + 2 * B := by positivity
  have hc := Nat.ceil_lt_add_one hy0
  have hbase : (3 * (⌈1000 * (d : ℝ) * S ^ 2 + 2 * B⌉₊ : ℝ)) ≤ X ^ 4 := by
    nlinarith
  set Y : ℝ := 10 ^ 12 * (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 with hY
  have hXY : X ≤ Y := by
    have h1 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 7 := pow_le_pow_right₀ hd' (by norm_num)
    have h2 : (1 : ℝ) ≤ 144 ^ (2 * d) := one_le_pow₀ (by norm_num)
    have h3 : (D : ℝ) ≤ (D : ℝ) ^ 8 := le_self_pow₀ hD' (by norm_num)
    calc X = 10 ^ 12 * (d : ℝ) ^ 5 * 2 ^ d * 1 * D * (h + 1) ^ 2 := by rw [hX]; ring
      _ ≤ Y := by rw [hY]; gcongr
  have submodule_morphism_sum : (3 * (⌈1000 * (d : ℝ) * S ^ 2 + 2 * B⌉₊ : ℝ)) ≤ Y ^ 4 :=
    hbase.trans (pow_le_pow_left₀ h_log_height_nonneg_3 hXY 4)
  unfold bound_exponential non_cm_effective_bound
  rw [← hY, pow_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) submodule_morphism_sum d

end valuation_height_bounds_4
