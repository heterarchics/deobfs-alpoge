module
public import Proofs.abc_quality_growth_bound

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds Finset

private theorem reduced_pair_positive_coprime_abc_discriminant_gcd_3 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : elliptic_curve_discriminant A B ≠ 0) :
    0 < (reduced_invariant_pair A B).1 ∧ 0 < (reduced_invariant_pair A B).2 ∧
      (reduced_invariant_pair A B).1.Coprime (reduced_invariant_pair A B).2 := by
  have pow_g_plus_one_pos : 0 < discriminant_gcd A B :=
    Nat.gcd_pos_of_pos_left _ (by have := Int.natAbs_pos.mpr hA; positivity)
  have hu : ((discriminant_gcd A B : ℕ) : ℤ) ∣ 4 * A ^ 3 := Int.ofNat_dvd_left.mpr (by
    simpa [discriminant_gcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _)
  have boolean_component_weight : ((discriminant_gcd A B : ℕ) : ℤ) ∣ 27 * B ^ 2 := Int.ofNat_dvd_left.mpr (by
    simpa [discriminant_gcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _)
  have hu' : reduced_a_invariant A B * discriminant_gcd A B = 4 * A ^ 3 := Int.ediv_mul_cancel hu
  have hv' : reduced_b_invariant A B * discriminant_gcd A B = 27 * B ^ 2 := Int.ediv_mul_cancel boolean_component_weight
  have hw' : sum_reduced_invariants A B * discriminant_gcd A B = elliptic_curve_discriminant A B := by
    rw [sum_reduced_invariants, add_mul, hu', hv', elliptic_curve_discriminant]
  have hu0 : reduced_a_invariant A B ≠ 0 := fun h ↦ hA (by simpa [h] using hu'.symm)
  have cons_le_sum_pairs : reduced_b_invariant A B ≠ 0 := fun h ↦ hB (by simpa [h] using hv'.symm)
  have hw0 : sum_reduced_invariants A B ≠ 0 := fun h ↦ hD (by simpa [h] using hw'.symm)
  have hua : (reduced_a_invariant A B).natAbs = 4 * A.natAbs ^ 3 / discriminant_gcd A B := by
    refine (Nat.div_eq_of_eq_mul_left pow_g_plus_one_pos ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hu').symm
  have hva : (reduced_b_invariant A B).natAbs = 27 * B.natAbs ^ 2 / discriminant_gcd A B := by
    refine (Nat.div_eq_of_eq_mul_left pow_g_plus_one_pos ?_).symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using (congrArg Int.natAbs hv').symm
  have huv : IsCoprime (reduced_a_invariant A B) (reduced_b_invariant A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hua, hva]
    exact Nat.coprime_div_gcd_div_gcd pow_g_plus_one_pos
  obtain ⟨x, y, hxy⟩ := huv
  have hwu : IsCoprime (sum_reduced_invariants A B) (reduced_a_invariant A B) :=
    ⟨y, x - y, by rw [sum_reduced_invariants]; linear_combination hxy⟩
  have hvw : IsCoprime (reduced_b_invariant A B) (sum_reduced_invariants A B) :=
    ⟨y - x, x, by rw [sum_reduced_invariants]; linear_combination hxy⟩
  have hcop : ∀ {m k : ℤ}, IsCoprime m k → m.natAbs.Coprime k.natAbs :=
    fun h ↦ Int.isCoprime_iff_gcd_eq_one.mp h
  unfold reduced_invariant_pair
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr cons_le_sum_pairs, hcop ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, hcop hwu⟩
  · exact ⟨Int.natAbs_pos.mpr cons_le_sum_pairs, Int.natAbs_pos.mpr hw0, hcop hvw⟩

private theorem radical_lower_bound (m : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem pair_quantity_at_least_one (A B : ℤ) : 1 ≤ coprime_large_prime_product A B :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem power_bound_c_H_exponent {c H : ℝ} (hc : 0 < c) (hH : 1 ≤ H) (h_card_mul_le : c ≤ 31 * H) :
    c * H ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
  have h_alg_indep_apply : 0 < H := one_pos.trans_le hH
  have hsplit : c = c ^ ((5 : ℝ) / 6) * c ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add hc]; norm_num
  have h31 : (31 : ℝ) ^ ((1 : ℝ) / 6) ≤ 31 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h_c6_eq : c ^ ((1 : ℝ) / 6) ≤ 31 * H ^ ((1 : ℝ) / 6) :=
    calc c ^ ((1 : ℝ) / 6) ≤ (31 * H) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 31 ^ ((1 : ℝ) / 6) * H ^ ((1 : ℝ) / 6) := Real.mul_rpow (by norm_num) h_alg_indep_apply.le
      _ ≤ 31 * H ^ ((1 : ℝ) / 6) := by gcongr
  have inv_aeval_in_adjoin : H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6) = 1 := by
    rw [← Real.rpow_add h_alg_indep_apply]; norm_num
  calc c * H ^ (-(1 : ℝ) / 6)
      = c ^ ((5 : ℝ) / 6) * (c ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by
        rw [← mul_assoc, ← hsplit]
    _ ≤ c ^ ((5 : ℝ) / 6) * (31 * H ^ ((1 : ℝ) / 6) * H ^ (-(1 : ℝ) / 6)) := by gcongr
    _ = 31 * c ^ ((5 : ℝ) / 6) := by rw [mul_assoc, inv_aeval_in_adjoin]; ring

private theorem count_bound_via_kth_power (hPR : abc_quality_bound_real_and_sum) {K : ℕ → ℕ} (hK : abc_growth_bound_via_K K)
    {X Z : ℝ} (hX : 1 ≤ X) (morphism_evaluation_at_points : 1 ≤ Z) {A B : ℤ} (h : integer_point_in_box X Z A B) :
    (coprime_large_prime_product A B : ℝ) ≤ constant_2_12_3_14 * threshold_K K * X ^ 9 := by
  obtain ⟨h_main_bound_2, hA, hB, hD, hN, hH⟩ := h
  obtain ⟨ha, hb, hab⟩ := reduced_pair_positive_coprime_abc_discriminant_gcd_3 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_main_bound_2 hA hB hD
  set a := (reduced_invariant_pair A B).1
  set b := (reduced_invariant_pair A B).2
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_c_def
  set R : ℝ := (constant_2_12_3_14 : ℝ)
  have hR : 1 ≤ R := by simp [R, constant_2_12_3_14]
  have one_le_h : 1 ≤ (max_cubic_quadratic A B : ℝ) := morphism_evaluation_at_points.trans hH
  have hr : 1 ≤ (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) := by exact_mod_cast radical_lower_bound _
  have hs : 1 ≤ (coprime_large_prime_product A B : ℝ) := by exact_mod_cast pair_quantity_at_least_one A B
  have hc : 0 < c := by rw [h_c_def]; exact_mod_cast Nat.add_pos_left ha b
  have h_card_mul_le : c ≤ 31 * max_cubic_quadratic A B := by rw [h_c_def]; exact_mod_cast h2
  have house_pow_le_pow_house : 0 ≤ (max_cubic_quadratic A B : ℝ) ^ (-(1 : ℝ) / 6) := by positivity
  have hrs : (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) * coprime_large_prime_product A B ≤
      R * X * (c * (max_cubic_quadratic A B : ℝ) ^ (-(1 : ℝ) / 6)) :=
    h1.trans (by rw [← mul_assoc]; gcongr)
  have delta_bound_hypothesis : (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ≤ 31 * R * X * c ^ ((5 : ℝ) / 6) :=
    calc (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ≤ (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) * coprime_large_prime_product A B :=
          le_mul_of_one_le_right (by positivity) hs
      _ ≤ R * X * (c * (max_cubic_quadratic A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
      _ ≤ R * X * (31 * c ^ ((5 : ℝ) / 6)) := by
        exact mul_le_mul_of_nonneg_left (power_bound_c_H_exponent hc one_le_h h_card_mul_le) (by positivity)
      _ = 31 * R * X * c ^ ((5 : ℝ) / 6) := by ring
  have hL : 1 ≤ 31 * R * X := by nlinarith
  have c_le_x : c ≤ threshold_K K * X ^ 8 :=
    calc c ≤ (K 34 : ℝ) ^ 7 * (31 * R * X) ^ 8 := hK _ hL a b ha hb hab delta_bound_hypothesis
      _ = ((K 34 ^ 7 * (31 * constant_2_12_3_14) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast [R]; ring
      _ ≤ threshold_K K * X ^ 8 := by
        gcongr; exact_mod_cast le_max_right _ _
  calc (coprime_large_prime_product A B : ℝ) ≤ (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) * coprime_large_prime_product A B :=
        le_mul_of_one_le_left (by positivity) hr
    _ ≤ R * X * (c * (max_cubic_quadratic A B : ℝ) ^ (-(1 : ℝ) / 6)) := hrs
    _ ≤ R * X * (threshold_K K * X ^ 8 * 1) := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos one_le_h (by norm_num)
    _ = R * threshold_K K * X ^ 9 := by ring

private theorem log_floor_bound {P X : ℝ} (hP : 1 ≤ P) (hX : 1 ≤ X) (n : ℕ) :
    1 + Real.log ⌊P * X ^ 9⌋₊ ≤
      (1 + P + 36 * ((n : ℝ) + 1)) * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_epsilon_def
  have hε : 0 < ε := by positivity
  have h_log_height_nonneg_2 : 0 < X := one_pos.trans_le hX
  have h_one_le_2 : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have gauss_theta_witness : 1 ≤ P * X ^ 9 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ hX)
  have h_floor_le : Real.log ⌊P * X ^ 9⌋₊ ≤ Real.log (P * X ^ 9) := by
    rcases Nat.eq_zero_or_pos ⌊P * X ^ 9⌋₊ with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg gauss_theta_witness
    · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le (by linarith))
  have nonvanishing_log_representation : Real.log (P * X ^ 9) = Real.log P + 9 * Real.log X := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have h_log_x_ge_one : Real.log X ≤ 2 * ((n : ℝ) + 1) * X ^ ε := by
    have h := Real.log_le_rpow_div h_log_height_nonneg_2.le hε
    rwa [h_epsilon_def, div_div_eq_mul_div, div_one, mul_comm, ← h_epsilon_def] at h
  have log_witness_bound : Real.log P ≤ P := Real.log_le_self (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h_one_le_2 (by linarith : (0 : ℝ) ≤ 1 + P),
    mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (by positivity : (0 : ℝ) ≤ X ^ ε)]

theorem main_result_8 : constant_bound_implies_growth_property := by
  intro hPR K C hK hT n X Z hX morphism_evaluation_at_points S hS
  set ε : ℝ := 1 / (2 * ((n : ℝ) + 1)) with h_epsilon_def
  set P : ℝ := (constant_2_12_3_14 : ℝ) * threshold_K K with h_p_def
  set N := ⌊P * X ^ 9⌋₊
  set T : ℝ := (composite_bound_n K C n : ℝ) * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6) with newton_map
  have hP : 1 ≤ P := by
    refine one_le_mul_of_one_le_of_one_le (by simp [constant_2_12_3_14]) ?_
    exact_mod_cast one_le_two.trans (le_max_left 2 _)
  have h_log_height_nonneg_2 : 0 < X := one_pos.trans_le hX
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo (fun q ↦ coprime_large_prime_product q.1 q.2) (Icc 1 N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨pair_quantity_at_least_one _ _, Nat.le_floor (count_bound_via_kth_power hPR hK hX morphism_evaluation_at_points (hS q hq))⟩
  have last_component (s : ℕ) (hs : s ∈ Icc 1 N) :
      ((S.filter (fun q ↦ coprime_large_prime_product q.1 q.2 = s)).card : ℝ) ≤ T / s :=
    hT n X Z hX morphism_evaluation_at_points s (Finset.mem_Icc.mp hs).1 _ fun q hq ↦
      ⟨hS q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have valuation_subring_integral_2 : 0 ≤ T := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h_log_height_nonneg_2.le _))
    (Real.rpow_nonneg (zero_le_one.trans morphism_evaluation_at_points) _)
  have exp_nilpotent_intertiner : X ^ (1 + 1 / ((n : ℝ) + 1)) = X ^ (1 + ε) * X ^ ε := by
    rw [← Real.rpow_add h_log_height_nonneg_2, h_epsilon_def]; congr 1; field_simp; ring
  calc (S.card : ℝ)
      = ∑ s ∈ Icc 1 N, ((S.filter (fun q ↦ coprime_large_prime_product q.1 q.2 = s)).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ s ∈ Icc 1 N, T / s := Finset.sum_le_sum last_component
    _ = T * harmonic N := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ T * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) valuation_subring_integral_2
    _ ≤ T * ((1 + P + 36 * ((n : ℝ) + 1)) * X ^ ε) :=
        mul_le_mul_of_nonneg_left (log_floor_bound hP hX n) valuation_subring_integral_2
    _ = amplified_bound_n K C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
        rw [exp_nilpotent_intertiner, amplified_bound_n, newton_map, h_p_def]; push_cast; ring

end valuation_height_bounds_4.abc_discriminant_gcd
