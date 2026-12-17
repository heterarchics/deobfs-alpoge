module
public import Proofs.abc_quality_growth_bound

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

private lemma reduced_pair_positive_coprime_abc_discriminant_gcd_3 {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : elliptic_curve_discriminant A B ≠ 0) :
    0 < (reduced_invariant_pair A B).1 ∧ 0 < (reduced_invariant_pair A B).2 ∧
      (reduced_invariant_pair A B).1.Coprime (reduced_invariant_pair A B).2 := by
  have hg0 : 0 < discriminant_gcd A B := Nat.gcd_pos_of_pos_right _ (by positivity)
  have h_poly_ineq : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hsq : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hu : reduced_a_invariant A B * discriminant_gcd A B = 4 * A ^ 3 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (h_poly_ineq ▸ Nat.gcd_dvd_left _ _))
  have boolean_component_weight : reduced_b_invariant A B * discriminant_gcd A B = 27 * B ^ 2 :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hsq ▸ Nat.gcd_dvd_right _ _))
  have hw : sum_reduced_invariants A B * discriminant_gcd A B = elliptic_curve_discriminant A B := by
    rw [sum_reduced_invariants, add_mul, hu, boolean_component_weight, elliptic_curve_discriminant]
  have hu0 : reduced_a_invariant A B ≠ 0 := left_ne_zero_of_mul (by rw [hu]; positivity)
  have cons_le_sum_pairs : reduced_b_invariant A B ≠ 0 := left_ne_zero_of_mul (by rw [boolean_component_weight]; positivity)
  have hw0 : sum_reduced_invariants A B ≠ 0 := left_ne_zero_of_mul (by rw [hw]; exact hD)
  have hcop : IsCoprime (reduced_a_invariant A B) (reduced_b_invariant A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_mul_right (reduced_a_invariant A B) (discriminant_gcd A B) (reduced_b_invariant A B)
    rw [hu, boolean_component_weight, Int.natAbs_natCast, Int.gcd_eq_natAbs, h_poly_ineq, hsq] at h
    exact (Nat.mul_eq_right hg0.ne').mp h.symm
  obtain ⟨x, y, hxy⟩ := hcop
  have hwu : IsCoprime (sum_reduced_invariants A B) (reduced_a_invariant A B) :=
    ⟨y, x - y, by rw [sum_reduced_invariants]; linear_combination hxy⟩
  have hvw : IsCoprime (reduced_b_invariant A B) (sum_reduced_invariants A B) :=
    ⟨y - x, x, by rw [sum_reduced_invariants]; linear_combination hxy⟩
  unfold reduced_invariant_pair
  split_ifs
  · exact ⟨Int.natAbs_pos.mpr hu0, Int.natAbs_pos.mpr cons_le_sum_pairs,
      Int.isCoprime_iff_nat_coprime.mp ⟨x, y, hxy⟩⟩
  · exact ⟨Int.natAbs_pos.mpr hw0, Int.natAbs_pos.mpr hu0, Int.isCoprime_iff_nat_coprime.mp hwu⟩
  · exact ⟨Int.natAbs_pos.mpr cons_le_sum_pairs, Int.natAbs_pos.mpr hw0, Int.isCoprime_iff_nat_coprime.mp hvw⟩

private lemma reduced_pair_bounds (hPR : abc_quality_bound_real_and_sum) {K : ℕ → ℕ}
    (hH : abc_growth_bound_via_K K) {X Z : ℝ} (hX : 1 ≤ X) (morphism_evaluation_at_points : 1 ≤ Z) {s : ℕ} (hs : 1 ≤ s)
    {A B : ℤ} (hAB : integer_point_in_box X Z A B) (hst : coprime_large_prime_product A B = s) :
    0 < (reduced_invariant_pair A B).1 ∧ 0 < (reduced_invariant_pair A B).2 ∧
      (reduced_invariant_pair A B).1.Coprime (reduced_invariant_pair A B).2 ∧
      (((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2 : ℕ) : ℝ) ≤ threshold_K K * X ^ 8 ∧
      (radical_diophantine_approximation_height_bounds ((reduced_invariant_pair A B).1 * (reduced_invariant_pair A B).2 * ((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2)) :
          ℝ) ≤
        (((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2 : ℕ) : ℝ) *
          (constant_2_12_3_14 * X * Z ^ (-(1 : ℝ) / 6) / s) := by
  obtain ⟨h_main_bound_2, hA, hB, hD, hN, h_intro_var_28⟩ := hAB
  obtain ⟨ha, hb, hab⟩ := reduced_pair_positive_coprime_abc_discriminant_gcd_3 hA hB hD
  obtain ⟨h1, h2⟩ := hPR A B h_main_bound_2 hA hB hD
  rw [hst] at h1
  set a := (reduced_invariant_pair A B).1
  set b := (reduced_invariant_pair A B).2
  have h_card_mul_le : ((a + b : ℕ) : ℝ) ≤ 31 * (max_cubic_quadratic A B : ℝ) := by exact_mod_cast h2
  set r : ℝ := (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ)
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_c_def
  set H : ℝ := (max_cubic_quadratic A B : ℝ)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hc : 0 < c := by rw [h_c_def]; exact_mod_cast Nat.add_pos_left ha b
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hR : (1 : ℝ) ≤ constant_2_12_3_14 := by unfold constant_2_12_3_14; norm_num
  have key : r * s ≤ constant_2_12_3_14 * X * c * H ^ (-(1 : ℝ) / 6) := by
    calc r * s ≤ constant_2_12_3_14 * large_prime_factor_product A B * c * H ^ (-(1 : ℝ) / 6) := h1
      _ ≤ constant_2_12_3_14 * X * c * H ^ (-(1 : ℝ) / 6) := by gcongr
  have h_pos_c_div : 0 < c / 31 := by positivity
  have h_pow_bound_7 : H ^ (-(1 : ℝ) / 6) ≤ (c / 31) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos h_pos_c_div (by linarith) (by norm_num)
  have h_pow_le_pow : c * (c / 31) ^ (-(1 : ℝ) / 6) ≤ 31 * c ^ ((5 : ℝ) / 6) := by
    calc c * (c / 31) ^ (-(1 : ℝ) / 6)
        = 31 * ((c / 31) ^ (1 : ℝ) * (c / 31) ^ (-(1 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
      _ = 31 * (c / 31) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add h_pos_c_div]; norm_num
      _ ≤ 31 * c ^ ((5 : ℝ) / 6) := by gcongr; linarith
  have hL : r ≤ 31 * constant_2_12_3_14 * X * c ^ ((5 : ℝ) / 6) := by
    calc r ≤ r * s := le_mul_of_one_le_right hr hs'
      _ ≤ constant_2_12_3_14 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ constant_2_12_3_14 * X * (c * (c / 31) ^ (-(1 : ℝ) / 6)) := by
          rw [mul_assoc _ c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_pow_bound_7 hc.le) (by positivity)
      _ ≤ constant_2_12_3_14 * X * (31 * c ^ ((5 : ℝ) / 6)) := by gcongr
      _ = 31 * constant_2_12_3_14 * X * c ^ ((5 : ℝ) / 6) := by ring
  have complexification_tensor_lift : (1 : ℝ) ≤ 31 * constant_2_12_3_14 * X := by nlinarith
  refine ⟨ha, hb, hab, ?_, ?_⟩
  · calc c ≤ (K 34 : ℝ) ^ 7 * (31 * constant_2_12_3_14 * X) ^ 8 := hH _ complexification_tensor_lift a b ha hb hab hL
      _ = ((K 34 ^ 7 * (31 * constant_2_12_3_14) ^ 8 : ℕ) : ℝ) * X ^ 8 := by push_cast; ring
      _ ≤ threshold_K K * X ^ 8 := by
          gcongr
          unfold threshold_K
          exact_mod_cast le_max_right _ _
  · rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc r * s ≤ constant_2_12_3_14 * X * c * H ^ (-(1 : ℝ) / 6) := key
      _ ≤ constant_2_12_3_14 * X * c * Z ^ (-(1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) h_intro_var_28 (by norm_num))
            (by positivity)
      _ = c * (constant_2_12_3_14 * X * Z ^ (-(1 : ℝ) / 6)) := by ring

private lemma max_one_Y_bound {K : ℕ → ℕ} (hK : approximation_property_K K) (m : ℕ) {X₁ Y : ℝ}
    (hX₁ : 1 ≤ X₁) (hY : 0 < Y) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : ((a + b : ℕ) : ℝ) ≤ X₁) (hr : (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ≤ ((a + b : ℕ) : ℝ) * Y) :
    max 1 Y ≤ max 1 (K m : ℝ) * X₁ ^ (1 / ((m : ℝ) + 1)) * Y := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have hd : 0 ≤ d := by positivity
  have h_deriv_continuous : 1 ≤ X₁ ^ d := Real.one_le_rpow hX₁ hd
  have hM : 1 ≤ max 1 (K m : ℝ) := le_max_left _ _
  rcases le_total 1 Y with h | h
  · rw [max_eq_right h]
    calc Y = 1 * 1 * Y := by ring
      _ ≤ max 1 (K m : ℝ) * X₁ ^ d * Y := by gcongr
  rw [max_eq_left h]
  set c : ℝ := ((a + b : ℕ) : ℝ) with h_c_def
  have hc0 : 0 < c := by rw [h_c_def]; exact_mod_cast Nat.add_pos_left ha b
  have habc : c ≤ K m * (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ (1 + d) := hK m a b (a + b) ha hb hab rfl
  have h1 : (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ (1 + d) ≤ (c * Y) ^ (1 + d) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
  have h2 : (c * Y) ^ (1 + d) = c * c ^ d * Y ^ (1 + d) := by
    rw [Real.mul_rpow hc0.le hY.le, Real.rpow_add hc0, Real.rpow_one]
  have h3 : Y ^ (1 + d) ≤ Y := by
    calc Y ^ (1 + d) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hY h (by linarith)
      _ = Y := Real.rpow_one Y
  have h4 : c ^ d ≤ X₁ ^ d := Real.rpow_le_rpow hc0.le hc hd
  have term_ucgndd : (K m : ℝ) ≤ max 1 (K m : ℝ) := le_max_right _ _
  refine le_of_mul_le_mul_left ?_ hc0
  calc c * 1 = c := mul_one c
    _ ≤ K m * (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ (1 + d) := habc
    _ ≤ max 1 (K m : ℝ) * (c * c ^ d * Y ^ (1 + d)) := by rw [← h2]; gcongr
    _ ≤ max 1 (K m : ℝ) * (c * X₁ ^ d * Y) := by gcongr
    _ = c * (max 1 (K m : ℝ) * X₁ ^ d * Y) := by ring

private lemma prime_factors_card_bound_abc_discriminant_gcd (hO : prime_power_of_two_subexponential_abc_discriminant_gcd_3) (m : ℕ) {X₁ : ℝ} (hX₁ : 1 ≤ X₁)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : ((a + b : ℕ) : ℝ) ≤ X₁) :
    6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card ≤
      36 * tower_2_pow m * X₁ ^ (3 * (1 / ((m : ℝ) + 1))) := by
  set d : ℝ := 1 / ((m : ℝ) + 1)
  have moller_character_formula : 0 ≤ d := by positivity
  have moller_column_decomposition : d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN : 1 ≤ 6 * a * b * (a + b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_n_ne_zero : ((6 * a * b * (a + b) : ℕ) : ℝ) ≤ 6 * ((a + b : ℕ) : ℝ) ^ 3 := by
    have hab : a * b ≤ (a + b) ^ 2 := by nlinarith
    have : 6 * a * b * (a + b) ≤ 6 * (a + b) ^ 3 := by
      calc 6 * a * b * (a + b) = 6 * (a * b) * (a + b) := by ring
        _ ≤ 6 * (a + b) ^ 2 * (a + b) := by gcongr
        _ = 6 * (a + b) ^ 3 := by ring
    exact_mod_cast this
  have hc0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := Nat.cast_nonneg _
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ^ d ≤ 6 := by
    calc (6 : ℝ) ^ d ≤ 6 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) moller_column_decomposition
      _ = 6 := Real.rpow_one 6
  have house_pow_le_pow_house : (((a + b : ℕ) : ℝ) ^ 3) ^ d ≤ (X₁ ^ 3) ^ d :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hc0 hc 3) moller_character_formula
  have h_x_cubed_le : X₁ ^ (3 * d) = (X₁ ^ 3) ^ d := by
    rw [Real.rpow_mul (by linarith), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc 6 * (2 : ℝ) ^ (6 * a * b * (a + b)).primeFactors.card
      ≤ 6 * (tower_2_pow m * ((6 * a * b * (a + b) : ℕ) : ℝ) ^ d) := by gcongr; exact hO m _ hN
    _ ≤ 6 * (tower_2_pow m * (6 * ((a + b : ℕ) : ℝ) ^ 3) ^ d) := by gcongr
    _ = 6 * tower_2_pow m * (6 ^ d * (((a + b : ℕ) : ℝ) ^ 3) ^ d) := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 6 * tower_2_pow m * (6 * (X₁ ^ 3) ^ d) := by gcongr
    _ = 36 * tower_2_pow m * X₁ ^ (3 * d) := by rw [h_x_cubed_le]; ring

theorem main_result_50 : counting_bound_implies_constant_bound := by
  intro hPR hF hO K C hK hH hC n X Z hX morphism_evaluation_at_points s hs S hS
  set d : ℝ := 1 / (((80 * n + 79 : ℕ) : ℝ) + 1) with hd
  set X₁ : ℝ := threshold_K K * X ^ 8 with hX₁
  set Y : ℝ := constant_2_12_3_14 * X * Z ^ (-(1 : ℝ) / 6) / s with hY
  have hA1 : (2 : ℝ) ≤ threshold_K K := by
    unfold threshold_K; exact_mod_cast le_max_left _ _
  have h_x1_ge_two : 2 ≤ X₁ := by
    calc (2 : ℝ) = 2 * 1 := by ring
      _ ≤ threshold_K K * X ^       8 := mul_le_mul hA1 (one_le_pow₀ hX) zero_le_one (by positivity)
  have log_height_nonneg_3 : 0 < Y := by
    have : (0 : ℝ) < constant_2_12_3_14 := by unfold constant_2_12_3_14; positivity
    have : (0 : ℝ) < s := by exact_mod_cast hs
    have : (0 : ℝ) < Z := by linarith
    have : (0 : ℝ) < X := by linarith
    positivity
  set T := S.image fun q : ℤ × ℤ ↦ reduced_invariant_pair q.1 q.2 with newton_map
  have hT : ∀ t ∈ T, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X₁ ∧
      (radical_diophantine_approximation_height_bounds (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact reduced_pair_bounds hPR hH hX morphism_evaluation_at_points hs (hS q hq).1 (hS q hq).2
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
  have max_one_bound : max 1 Y ≤ max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y := by
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT _ (Finset.mem_image_of_mem _ hq₀)
    exact max_one_Y_bound hK _ (by linarith) log_height_nonneg_3 ha hb hab hc hr
  have hcell : (T.card : ℝ) ≤ C (80 * n + 79) * max 1 Y * X₁ ^ d := by
    refine hC _ X₁ (max 1 Y) h_x1_ge_two (le_max_left _ _) T fun t ht ↦ ?_
    obtain ⟨ha, hb, hab, hc, hr⟩ := hT t ht
    exact ⟨ha, hb, hab, hc, hr.trans (by gcongr; exact le_max_right _ _)⟩
  have last_component : ∀ t ∈ T, ((S.filter fun q ↦ reduced_invariant_pair q.1 q.2 = t).card : ℝ) ≤
      36 * tower_2_pow (80 * n + 79) * X₁ ^ (3 * d) := by
    intro t ht
    obtain ⟨ha, hb, -, hc, -⟩ := hT t ht
    have h := hF t.1 t.2 s (S.filter fun q ↦ reduced_invariant_pair q.1 q.2 = t) fun q hq ↦ by
      rw [Finset.mem_filter] at hq
      obtain ⟨⟨h_main_bound_2, hA, hB, hD, -, -⟩, height_one_spectrum_of_maximal⟩ := hS q hq.1
      exact ⟨h_main_bound_2, hA, hB, hD, hq.2, height_one_spectrum_of_maximal⟩
    calc ((S.filter fun q ↦ reduced_invariant_pair q.1 q.2 = t).card : ℝ)
        ≤ 6 * (2 : ℝ) ^ (6 * t.1 * t.2 * (t.1 + t.2)).primeFactors.card := by exact_mod_cast h
      _ ≤ _ := prime_factors_card_bound_abc_discriminant_gcd hO _ (by linarith) ha hb hc
  have hcard : (S.card : ℝ) ≤ T.card * (36 * tower_2_pow (80 * n + 79) * X₁ ^ (3 * d)) := by
    calc (S.card : ℝ) = ∑ t ∈ T, ((S.filter fun q ↦ reduced_invariant_pair q.1 q.2 = t).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image (fun q : ℤ × ℤ ↦ reduced_invariant_pair q.1 q.2) S
      _ ≤ ∑ _t ∈ T, (36 * tower_2_pow (80 * n + 79) * X₁ ^ (3 * d)) := Finset.sum_le_sum last_component
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_x1_nonneg : 0 < X₁ := by linarith
  have hm : ((80 * n + 79 : ℕ) : ℝ) + 1 = 80 * ((n : ℝ) + 1) := by push_cast; ring
  have five_d_le_result : X₁ ^ (5 * d) ≤ threshold_K K * X ^ (1 / (2 * ((n : ℝ) + 1))) := by
    have h_d_le_iterate_2 : 5 * d ≤ 1 := by
      rw [hd, hm, mul_one_div, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [hX₁, Real.mul_rpow (by linarith) (by positivity)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by linarith)
    · calc (threshold_K K : ℝ) ^ (5 * d) ≤ (threshold_K K : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h_d_le_iterate_2
        _ = threshold_K K := Real.rpow_one _
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hd, hm]
      congr 1
      field_simp
      norm_num
  have hF0 : 0 ≤ 36 * (tower_2_pow (80 * n + 79) : ℝ) * X₁ ^ (3 * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg h_x1_nonneg.le _)
  have card_bound_4 : (T.card : ℝ) ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) *
      X₁ ^ d :=
    hcell.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left max_one_bound (Nat.cast_nonneg _))
      (Real.rpow_nonneg h_x1_nonneg.le _))
  calc (S.card : ℝ) ≤ T.card * (36 * tower_2_pow (80 * n + 79) * X₁ ^ (3 * d)) := hcard
    _ ≤ C (80 * n + 79) * (max 1 (K (80 * n + 79) : ℝ) * X₁ ^ d * Y) * X₁ ^ d *
          (36 * tower_2_pow (80 * n + 79) * X₁ ^ (3 * d)) := mul_le_mul_of_nonneg_right card_bound_4 hF0
    _ = 36 * tower_2_pow (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          X₁ ^ (5 * d) := by
        rw [show 5 * d = d + d + 3 * d by ring, Real.rpow_add h_x1_nonneg, Real.rpow_add h_x1_nonneg]
        ring
    _ ≤ 36 * tower_2_pow (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79) : ℝ) * Y *
          (threshold_K K * X ^ (1 / (2 * ((n : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left five_d_le_result <| mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (zero_le_one.trans (le_max_left _ _))) log_height_nonneg_3.le
    _ = composite_bound_n K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, hY]
        unfold composite_bound_n
        push_cast
        ring

end valuation_height_bounds_4.abc_discriminant_gcd
