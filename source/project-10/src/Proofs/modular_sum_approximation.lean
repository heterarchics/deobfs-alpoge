module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd Finset Real

private def mod_pair (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem toNat_mod_iff_cong {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem mod_pair_in_range_product {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    mod_pair m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [mod_pair, mem_product, mem_range]
  omega

private theorem mod_pair_eq_iff_cong_pair {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : mod_pair m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [mod_pair, Prod.ext_iff, toNat_mod_iff_cong hp.1, toNat_mod_iff_cong hp.2]

private theorem power_bound_cubic_root {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have h_log_height_nonneg_2 : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have house_pow_le_pow_house : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul h_log_height_nonneg_2.le]; norm_num
  rw [house_pow_le_pow_house, house_pow_le_pow_house]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg h_log_height_nonneg_2.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) h_log_height_nonneg_2.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg h_log_height_nonneg_2.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' h_log_height_nonneg_2.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg h_log_height_nonneg_2.le _)
  linarith

private noncomputable def main_term_weight (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  global_sign n p.1 p.2 *
    (archimedean_constant * (global_weight f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem sum_approximation_error_bound_weierstrass_curve_modular_arithmetic (h_factorization_4 : lattice_point_existence_valuation_height_bounds_5) (hper : modular_congruence_property)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : coefficient_bounded_property) {f : ℕ → ℤ → ℤ → ℕ} (hf : stable_mod_p_for_p_2_3 f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (h_n_le_x : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (forall_m_in_finset_icc : ∀ q : ℤ × ℤ, elliptic_curve_discriminant q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with mod_pair (n ^ 6) q = p, weighted_indicator f X n q.1 q.2 - main_term_weight f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans h_n_le_x
  have h_log_height_nonneg_2 : 0 < X := zero_lt_one.trans_le hX
  have intermediate_claim : ∀ q ∈ {q ∈ U | mod_pair (n ^ 6) q = p},
      global_sign n q.1 q.2 = global_sign n p.1 p.2 ∧
      (global_sign n p.1 p.2 ≠ 0 → global_weight f n q.1 q.2 = global_weight f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, mod_pair_eq_iff_cong_pair hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (global_sign n p.1 p.2) 0 with hs | hs
  · have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ q ∈ U with mod_pair (n ^ 6) q = p, weighted_indicator f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [weighted_indicator, (intermediate_claim q hq).1, hs]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, main_term_weight, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := global_weight f n p.1 p.2
  have boolean_component_weight := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure f n p.1 p.2).2 hn
  set S := {q ∈ U | mod_pair (n ^ 6) q = p ∧ ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with mod_pair (n ^ 6) q = p, weighted_indicator f X n q.1 q.2 =
      global_sign n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : mod_pair (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | mod_pair (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, weighted_indicator, (intermediate_claim q hq').1, (intermediate_claim q hq').2 hs, indicator_prop]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, mod_pair_eq_iff_cong_pair hp]
    constructor
    · rintro ⟨hq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
    · rintro ⟨hD0, hD, hA, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
      refine ⟨forall_m_in_finset_icc q hD0 hA (hD.trans ?_), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hD⟩
      exact mul_le_mul_of_nonneg_right boolean_component_weight.2 h_log_height_nonneg_2.le
  have v_measurable_wrt_z : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (boolean_component_weight.2.trans h_n_le_x) h_log_height_nonneg_2.le
  have fiber_count_indexed := h_factorization_4 (v * X) (X ^ 2) (mul_pos boolean_component_weight.1 h_log_height_nonneg_2) v_measurable_wrt_z (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(global_sign n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (homogeneous_poly_eval_bound_galois_valuation_analytic_structure f n p.1 p.2).1
  rw [hsum, main_term_weight, ← mul_sub, abs_mul]
  calc |(global_sign n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - archimedean_constant * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 fiber_count_indexed (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact power_bound_cubic_root hn hX (mul_pos boolean_component_weight.1 h_log_height_nonneg_2).le
          (mul_le_mul_of_nonneg_right boolean_component_weight.2 h_log_height_nonneg_2.le)

theorem main_result_modular_sum_formula : sum_formula_under_hypotheses := by
  intro h_factorization_4 hper homogeneous_poly_eval_bound_galois_valuation_analytic_structure f hf n X hn h_n_le_x U hU forall_m_in_finset_icc
  have hm : 0 < n ^ 6 := by positivity
  have h_log_height_nonneg_2 : 0 ≤ X := (Nat.cast_nonneg n).trans h_n_le_x
  have log_bound : archimedean_constant * counting_function_weierstrass_curve_modular_arithmetic f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), main_term_weight f X n p := by
    rw [sum_product, counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range]
    simp only [main_term_weight, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure f n a b).2 hn).1.le h_log_height_nonneg_2]
    ring
  rw [log_bound, ← sum_fiberwise_of_maps_to (fun q _ => mod_pair_in_range_product hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with mod_pair (n ^ 6) q = p, weighted_indicator f X n q.1 q.2 -
          main_term_weight f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with mod_pair (n ^ 6) q = p, weighted_indicator f X n q.1 q.2 -
            main_term_weight f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => sum_approximation_error_bound_weierstrass_curve_modular_arithmetic h_factorization_4 hper homogeneous_poly_eval_bound_galois_valuation_analytic_structure hf hn h_n_le_x hU forall_m_in_finset_icc hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
