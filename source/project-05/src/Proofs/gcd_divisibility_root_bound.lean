module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem gcd_divisibility_from_linear_relation_valuation_height_bounds_5_2 {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have boolean_component_weight : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu boolean_component_weight
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have h_support_finite_7 : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [h_support_finite_7]
  exact dvd_add (dvd_add (hu.mul_right _) (boolean_component_weight.mul_right _)) (hw.mul_right _)

private theorem padic_val_mul_le (h : radical_submultiplicative_properties) (x y : ℤ) :
    def_abs_int_to_nat (x * y) ≤ def_abs_int_to_nat x * def_abs_int_to_nat y := by
  unfold def_abs_int_to_nat
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem div_divides_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem root_bound_via_absolute_value (term_zudnvw : perfect_power_bound) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : def_kth_power_free k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (def_abs_int_to_nat x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have house_pow_le_pow_house : ((def_abs_int_to_nat x : ℝ)) ^ k ≤ M := by
    calc (def_abs_int_to_nat x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast term_zudnvw k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (def_abs_int_to_nat x : ℝ) = ((def_abs_int_to_nat x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem abc_conjecture_implies_generalized_linear : implication_to_valuation_height_bounds_5_4 := by
  intro delta_bound_hypothesis term_zudnvw ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu boolean_component_weight hw heq
  have cubic_diophantine_bound_for_helper_fn := h0
  simp only [mul_ne_zero_iff] at cubic_diophantine_bound_for_helper_fn
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, cons_le_sum_pairs⟩, hw0⟩ := cubic_diophantine_bound_for_helper_fn
  have h_support_finite_7 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB cons_le_sum_pairs) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with matrix_def_proof
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [matrix_def_proof, abs_neg]
  rw [hmax] at key
  have h_gcd_divisibility : (g : ℤ) ∣ A * B * C := gcd_divisibility_from_linear_relation_valuation_height_bounds_5_2 hgcd heq
  have h_g_le_x : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr h_support_finite_7) (Int.natAbs_dvd_natAbs.mpr h_gcd_divisibility)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs h_support_finite_7
    simp only [hX]
    exact_mod_cast h
  have h_u_in_m : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have norm_bound_4 : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_bound_result_2 : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have omega1_relation : 0 < M := lt_of_lt_of_le (by simpa using hu0) h_u_in_m
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have alg_elem_in_bot_over_alg_closed : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have h_integrally_closed : def_abs_int_to_nat (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * def_abs_int_to_nat u * def_abs_int_to_nat v * def_abs_int_to_nat w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (div_divides_of_dvd hga) (div_divides_of_dvd hgb)) (div_divides_of_dvd alg_elem_in_bot_over_alg_closed)
    calc _ ≤ def_abs_int_to_nat (A * B * C * u * v * w) :=
          delta_bound_hypothesis.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ def_abs_int_to_nat (A * B * C) * def_abs_int_to_nat u * def_abs_int_to_nat v * def_abs_int_to_nat w :=
          (padic_val_mul_le delta_bound_hypothesis _ _).trans (Nat.mul_le_mul_right _ ((padic_val_mul_le delta_bound_hypothesis _ _).trans
            (Nat.mul_le_mul_right _ (padic_val_mul_le delta_bound_hypothesis _ _))))
      _ ≤ (A * B * C).natAbs * def_abs_int_to_nat u * def_abs_int_to_nat v * def_abs_int_to_nat w := by
          gcongr
          exact delta_bound_hypothesis.2.2.1 _ (Int.natAbs_pos.mpr h_support_finite_7)
  set R : ℝ := (def_abs_int_to_nat (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with r_def
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * def_abs_int_to_nat u * def_abs_int_to_nat v * def_abs_int_to_nat w := by
          rw [r_def]
          exact_mod_cast h_integrally_closed
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact root_bound_via_absolute_value term_zudnvw hp hu h_u_in_m
          · exact root_bound_via_absolute_value term_zudnvw hq boolean_component_weight norm_bound_4
          · exact root_bound_via_absolute_value term_zudnvw hr hw h_bound_result_2
      _ = X * M ^ S := by rw [hS, Real.rpow_add omega1_relation, Real.rpow_add omega1_relation]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have h_weights_transform : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul omega1_relation.le]
  have place_log_norm_bound : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub omega1_relation, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos omega1_relation _)]
  exact place_log_norm_bound

end valuation_height_bounds_4
