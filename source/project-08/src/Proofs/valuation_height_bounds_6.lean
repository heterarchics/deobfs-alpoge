module
public import Proofs.abc_conjecture_fermat

namespace valuation_height_bounds_4

private theorem height_monotone_divisibility {x x' k k' : ℤ} (hx : x ∣ x') (hk : k ∣ k') (hk' : k' ≠ 0) :
    discriminant_radical_bound_valuation_height_bounds_5 x k ≤ discriminant_radical_bound_valuation_height_bounds_5 x' k' := by
  unfold discriminant_radical_bound_valuation_height_bounds_5
  calc ∏ p ∈ k.natAbs.primeFactors, (if (p : ℤ) ∣ x then p ^ 2 else p)
      ≤ ∏ p ∈ k.natAbs.primeFactors, (if (p : ℤ) ∣ x' then p ^ 2 else p) := by
        refine Finset.prod_le_prod fun p _ => ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (h1.trans hx) h2
        · exact Nat.le_self_pow two_ne_zero p
        · exact le_rfl
    _ ≤ ∏ p ∈ k'.natAbs.primeFactors, (if (p : ℤ) ∣ x' then p ^ 2 else p) := by
        refine Finset.prod_le_prod_of_subset_of_one_le
          (Nat.primeFactors_mono (Int.natAbs_dvd_natAbs.mpr hk) (Int.natAbs_ne_zero.mpr hk'))
          fun p hp _ => ?_
        have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        split_ifs
        · exact h1.trans (Nat.le_self_pow two_ne_zero p)
        · exact h1

private theorem height_submultiplicative_valuation_height_bounds_5 {x a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    discriminant_radical_bound_valuation_height_bounds_5 x (a * b) ≤ discriminant_radical_bound_valuation_height_bounds_5 x a * discriminant_radical_bound_valuation_height_bounds_5 x b := by
  unfold discriminant_radical_bound_valuation_height_bounds_5
  rw [Int.natAbs_mul,
    Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  have h1 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  split_ifs
  · positivity
  · exact h1

private theorem height_1728_bound_valuation_height_bounds_5 (x : ℤ) : discriminant_radical_bound_valuation_height_bounds_5 x 1728 ≤ 36 := by
  have h : (1728 : ℤ).natAbs.primeFactors = {2, 3} := by
    rw [show (1728 : ℤ).natAbs = 2 ^ 6 * 3 ^ 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    rfl
  unfold discriminant_radical_bound_valuation_height_bounds_5
  rw [h, Finset.prod_pair (by norm_num)]
  split_ifs <;> norm_num

public theorem hall_implies_curve_bound_valuation_height_bounds_5_3 : hall_implies_curve_bound_valuation_height_bounds_5_2 := by
  intro ε K hε h_frac_lt_five hK homogeneous_scaling_identity h_orthogonal_5 W hΔ exists_orthogonal_nilpotent_element
  classical
  let P : ℕ → Prop := fun u => 0 < u ∧ (u : ℤ) ^ 4 ∣ W.c₄ ∧ (u : ℤ) ^ 6 ∣ W.c₆
  have hP1 : P 1 := ⟨one_pos, by simp, by simp⟩
  have surj_witness : P (Nat.findGreatest P 6) := Nat.findGreatest_spec (by norm_num) hP1
  have hmax : ∀ v, P v → v ≤ Nat.findGreatest P 6 := fun v boolean_component_weight =>
    Nat.le_findGreatest (homogeneous_scaling_identity W hΔ exists_orthogonal_nilpotent_element v boolean_component_weight.1 boolean_component_weight.2.1 boolean_component_weight.2.2) boolean_component_weight
  have find_greatest_le_six : Nat.findGreatest P 6 ≤ 6 := Nat.findGreatest_le 6
  generalize Nat.findGreatest P 6 = u at surj_witness hmax find_greatest_le_six
  obtain ⟨hu0, ⟨x, hx⟩, ⟨y, hy⟩⟩ := surj_witness
  have hk : 1728 * W.Δ = (u : ℤ) ^ 12 * (x ^ 3 - y ^ 2) := by
    rw [W.c_relation, hx, hy]; ring
  have transition_matrix_existence : x ^ 3 - y ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hΔ (by omega)
  have hxy : x ^ 3 ≠ y ^ 2 := fun h => transition_matrix_existence (by rw [h, sub_self])
  have h_main_bound : no_high_power_divisibility x y := by
    rintro p hp ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hle := hmax (p * u) ⟨Nat.mul_pos hp.pos hu0,
      ⟨a, by rw [hx, ha]; push_cast; ring⟩, ⟨b, by rw [hy, hb]; push_cast; ring⟩⟩
    have := hp.two_le
    nlinarith
  have h_1728_ne_zero : (1728 : ℤ) ≠ 0 := by norm_num
  have h_nilpotent_3 : discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) ≤ 36 * curve_radical_bound W :=
    calc discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) ≤ discriminant_radical_bound_valuation_height_bounds_5 W.c₄ (1728 * W.Δ) :=
          height_monotone_divisibility ⟨(u : ℤ) ^ 4, by rw [hx]; ring⟩ ⟨(u : ℤ) ^ 12, by rw [hk]; ring⟩
            (mul_ne_zero h_1728_ne_zero hΔ)
      _ ≤ discriminant_radical_bound_valuation_height_bounds_5 W.c₄ 1728 * discriminant_radical_bound_valuation_height_bounds_5 W.c₄ W.Δ := height_submultiplicative_valuation_height_bounds_5 h_1728_ne_zero hΔ
      _ ≤ 36 * curve_radical_bound W := Nat.mul_le_mul_right _ (height_1728_bound_valuation_height_bounds_5 _)
  have hL : max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) =
      (u : ℤ) ^ 12 * max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := by
    have e1 : |W.c₄| ^ 3 = (u : ℤ) ^ 12 * |x| ^ 3 := by
      rw [hx, abs_mul, abs_pow, Nat.abs_cast]; ring
    have e2 : W.c₆ ^ 2 = (u : ℤ) ^ 12 * y ^ 2 := by rw [hy]; ring
    have eval_rename_sum_inr_eq_aeval_map : 1728 * |W.Δ| = (u : ℤ) ^ 12 * |x ^ 3 - y ^ 2| := by
      rw [show (1728 : ℤ) * |W.Δ| = |1728 * W.Δ| by rw [abs_mul]; norm_num, hk, abs_mul,
        abs_pow, Nat.abs_cast]
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, ← mul_max_of_nonneg _ _ (by positivity),
      ← mul_max_of_nonneg _ _ (by positivity)]
  have hH := h_orthogonal_5 x y hxy h_main_bound
  rw [hL, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  set M : ℤ := max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2|
  have omega1_relation : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (le_max_of_le_right (abs_nonneg _) : (0 : ℤ) ≤ M)
  have ha : 0 < (1 - 5 * ε) / 6 := by linarith
  have discriminant_bound_3 : K * (discriminant_radical_bound_valuation_height_bounds_5 x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε) ≤
      K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h_nilpotent_3)
      (by linarith)) (by linarith)
  have hMb : (M : ℝ) ≤ (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) :=
    calc (M : ℝ) = ((M : ℝ) ^ ((1 - 5 * ε) / 6)) ^ ((1 - 5 * ε) / 6)⁻¹ :=
          (Real.rpow_rpow_inv omega1_relation ha.ne').symm
      _ ≤ (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ ((1 - 5 * ε) / 6)⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg omega1_relation _) (hH.trans discriminant_bound_3) (inv_nonneg.mpr ha.le)
      _ = (K * (36 * (curve_radical_bound W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by rw [inv_div]
  have h_u_pow_twelve : (u : ℝ) ^ 12 ≤ 6 ^ 12 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast find_greatest_le_six) 12
  exact mul_le_mul h_u_pow_twelve hMb omega1_relation (by positivity)

end valuation_height_bounds_4
