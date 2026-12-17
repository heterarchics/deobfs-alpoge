module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem gcd_sum_zero_bound (delta_bound_hypothesis : radical_submultiplicative_properties) {a b c : ℤ} (habc : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Int.gcd a b * def_abs_int_to_nat (a / Int.gcd a b * (b / Int.gcd a b) * (c / Int.gcd a b)) ≤
      radical_diophantine_approximation_height_bounds (a.natAbs * b.natAbs) * c.natAbs := by
  obtain ⟨hmul, -, hle, hdvd⟩ := delta_bound_hypothesis
  have hga : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  have alg_elem_in_bot_over_alg_closed : (Int.gcd a b : ℤ) ∣ c := by
    rw [show c = -(a + b) by linarith]
    exact (dvd_add hga hgb).neg_right
  have habs : ∀ d : ℤ, (Int.gcd a b : ℤ) ∣ d →
      d.natAbs = Int.gcd a b * (d / Int.gcd a b).natAbs := fun d hd => by
    conv_lhs => rw [← Int.mul_ediv_cancel' hd]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hw : 0 < (c / Int.gcd a b).natAbs := by
    refine Int.natAbs_pos.mpr fun h => hc ?_
    rw [← Int.mul_ediv_cancel' alg_elem_in_bot_over_alg_closed, h, mul_zero]
  have hab : a.natAbs * b.natAbs ≠ 0 := by positivity
  rw [def_abs_int_to_nat, Int.natAbs_mul, Int.natAbs_mul, habs c alg_elem_in_bot_over_alg_closed]
  calc Int.gcd a b * radical_diophantine_approximation_height_bounds ((a / Int.gcd a b).natAbs * (b / Int.gcd a b).natAbs *
          (c / Int.gcd a b).natAbs)
      ≤ Int.gcd a b * (radical_diophantine_approximation_height_bounds (a.natAbs * b.natAbs) * (c / Int.gcd a b).natAbs) := by
        refine Nat.mul_le_mul_left _ ((hmul _ _).trans (Nat.mul_le_mul (hdvd _ _ ?_ hab)
          (hle _ hw)))
        rw [habs a hga, habs b hgb]
        exact mul_dvd_mul (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
    _ = radical_diophantine_approximation_height_bounds (a.natAbs * b.natAbs) * (Int.gcd a b * (c / Int.gcd a b).natAbs) := by ring

private theorem floor_abs_product_bound (delta_bound_hypothesis : radical_submultiplicative_properties) {A B x y : ℤ} {m n : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    radical_diophantine_approximation_height_bounds ((A * x ^ m).natAbs * (B * y ^ n).natAbs) ≤ def_abs_int_to_nat (A * B) * x.natAbs * y.natAbs := by
  obtain ⟨hmul, house_pow_le_pow_house, hle, -⟩ := delta_bound_hypothesis
  have h : (A * x ^ m).natAbs * (B * y ^ n).natAbs =
      (A * B).natAbs * x.natAbs ^ m * y.natAbs ^ n := by
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    ring
  rw [h]
  calc radical_diophantine_approximation_height_bounds ((A * B).natAbs * x.natAbs ^ m * y.natAbs ^ n)
      ≤ radical_diophantine_approximation_height_bounds ((A * B).natAbs) * radical_diophantine_approximation_height_bounds (x.natAbs ^ m) * radical_diophantine_approximation_height_bounds (y.natAbs ^ n) :=
        (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ def_abs_int_to_nat (A * B) * x.natAbs * y.natAbs := by
        rw [house_pow_le_pow_house _ _ hm, house_pow_le_pow_house _ _ hn]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hx)))
          (hle _ (Int.natAbs_pos.mpr hy))

private theorem real_power_exponent_bound {x : ℤ} {m : ℕ} {ε M : ℝ} (hε : 0 < ε) (hm : 1 ≤ m)
    (h : (x.natAbs : ℝ) ^ m ≤ M) :
    (x.natAbs : ℝ) ^ (1 + ε) ≤ M ^ ((1 : ℝ) / m * (1 + ε)) := by
  have hx : (x.natAbs : ℝ) ≤ M ^ ((1 : ℝ) / m) := by
    calc (x.natAbs : ℝ) = ((x.natAbs : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ M ^ ((1 : ℝ) / m) := by
          rw [one_div]
          exact Real.rpow_le_rpow (by positivity) h (by positivity)
  rw [Real.rpow_mul ((pow_nonneg (Nat.cast_nonneg _) m).trans h)]
  exact Real.rpow_le_rpow (by positivity) hx (by linarith)

theorem main_result_25 : implication_to_valuation_height_bounds_5_3 := by
  intro delta_bound_hypothesis ε K hε hcf A B x y m n hA hB hx hy hm hn hk
  have ha : A * x ^ m ≠ 0 := mul_ne_zero hA (pow_ne_zero _ hx)
  have hb : -(B * y ^ n) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hB (pow_ne_zero _ hy))
  have hc : -(A * x ^ m - B * y ^ n) ≠ 0 := neg_ne_zero.mpr hk
  have hsum : A * x ^ m + -(B * y ^ n) + -(A * x ^ m - B * y ^ n) = 0 := by ring
  have hbound := hcf _ _ _ hsum ha hb hc
  have log_height_eq_2 := gcd_sum_zero_bound delta_bound_hypothesis hsum ha hb hc
  rw [Int.natAbs_neg, Int.natAbs_neg] at log_height_eq_2
  replace log_height_eq_2 := log_height_eq_2.trans (Nat.mul_le_mul_right _
    (floor_abs_product_bound (A := A) (B := B) delta_bound_hypothesis hx hy hm hn))
  set g := Int.gcd (A * x ^ m) (-(B * y ^ n))
  set ρ := def_abs_int_to_nat (A * x ^ m / g * (-(B * y ^ n) / g) * (-(A * x ^ m - B * y ^ n) / g))
  set M := max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|
  have m_pos_x : 0 < M := lt_max_of_lt_left (abs_pos.mpr (by exact_mod_cast ha))
  have hM : M ≤ K * g * (ρ : ℝ) ^ (1 + ε) := by
    refine le_trans ?_ hbound
    push_cast
    simp only [abs_neg]
    exact max_le_max le_rfl (le_max_left _ _)
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast Int.gcd_pos_of_ne_zero_left _ ha
  have hK : 0 ≤ K := by
    by_contra hK
    have : K * g * (ρ : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        (by positivity)
    linarith
  have h_integer_power_bound (z C : ℤ) (j : ℕ) (hC : C ≠ 0) (hj : |(C : ℝ) * (z : ℝ) ^ j| ≤ M) :
      (z.natAbs : ℝ) ^ j ≤ M := by
    refine le_trans ?_ hj
    rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hC)
  have h_extra_50 := real_power_exponent_bound hε hm (h_integer_power_bound x A m hA (le_max_left _ _))
  have is_step_fn := real_power_exponent_bound hε hn (h_integer_power_bound y B n hB (le_max_right _ _))
  set R : ℝ := (def_abs_int_to_nat (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|
  have hR : 0 ≤ R := by positivity
  have w_rho_exists : (g : ℝ) * ρ ≤ R * ((x.natAbs : ℝ) * y.natAbs) := by
    calc (g : ℝ) * ρ ≤ ((def_abs_int_to_nat (A * B) * x.natAbs * y.natAbs *
          (A * x ^ m - B * y ^ n).natAbs : ℕ) : ℝ) := by exact_mod_cast log_height_eq_2
      _ = _ := by
          push_cast [R, Nat.cast_natAbs, Int.cast_abs]
          ring
  have log_bound_2 : M ≤ K * R ^ (1 + ε) * M ^ ((1 + ε) * ((1 : ℝ) / m + 1 / n)) := by
    calc M ≤ K * g * (ρ : ℝ) ^ (1 + ε) := hM
      _ ≤ K * ((g : ℝ) * ρ) ^ (1 + ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
          gcongr
          exact Real.self_le_rpow_of_one_le hg (by linarith)
      _ ≤ K * (R * ((x.natAbs : ℝ) * y.natAbs)) ^ (1 + ε) := by gcongr
      _ ≤ K * R ^ (1 + ε) * (M ^ ((1 : ℝ) / m * (1 + ε)) * M ^ ((1 : ℝ) / n * (1 + ε))) := by
          rw [Real.mul_rpow hR (by positivity), ← mul_assoc]
          gcongr
          rw [Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul h_extra_50 is_step_fn (by positivity) (by positivity)
      _ = K * R ^ (1 + ε) * M ^ ((1 + ε) * ((1 : ℝ) / m + 1 / n)) := by
          rw [← Real.rpow_add m_pos_x]
          ring_nf
  rw [Real.rpow_sub m_pos_x, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos m_pos_x _)]
  exact log_bound_2

end valuation_height_bounds_4
