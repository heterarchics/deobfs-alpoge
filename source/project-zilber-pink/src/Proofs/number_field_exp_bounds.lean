import Proofs.trace_dual_basis_estimate

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski.trace_dual_basis_house_bound

private theorem number_field_basic_bounds (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ scaled_convolution_partition_identity F ∧ 1 ≤ log_three_times_bound_plus_house F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (log_three_times_bound_plus_house F) ∧
      approximation_constant F ≤ Real.exp (log_three_times_bound_plus_house F) ∧ (1 : ℝ) ≤ ⌈8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F⌉₊ ∧
      2 * (⌈8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F⌉₊ : ℝ) ≤ Real.exp (3 * log_three_times_bound_plus_house F) := by
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_bit_decode_eq : (scaled_convolution_partition_identity F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [scaled_convolution_partition_identity]
  have log_norm_sub_log_two : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have linear_le_tower : (2 : ℝ) ≤ scaled_convolution_partition_identity F := by rw [h_bit_decode_eq]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have h_witness_50 : (scaled_convolution_partition_identity F : ℝ) ≤ 3 * finrank ℚ F := by rw [h_bit_decode_eq]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have log_disc_le_degree_const : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : approximation_constant F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := rfl
  have slope_eq_lambda : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp log_disc_le_degree_const
  have h_mu_prop : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ approximation_constant F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have d_pow_ineq : 2 ≤ approximation_constant F := by nlinarith
  have h_exp_log_eq : Real.exp (log_three_times_bound_plus_house F) = 3 * approximation_constant F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    unfold log_three_times_bound_plus_house
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * approximation_constant F ≤ Real.exp (log_three_times_bound_plus_house F) := by
    rw [h_exp_log_eq]; nlinarith
  have hX1 : 1 ≤ log_three_times_bound_plus_house F := by
    unfold log_three_times_bound_plus_house
    have reduction_coordinate_height_dichotomy : 1 ≤ Real.log (3 * approximation_constant F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have h_diff_at_zero : (finrank ℚ F : ℝ) ≤ Real.exp (log_three_times_bound_plus_house F) := by nlinarith
  set x : ℝ := 8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨linear_le_tower, hX1, h_diff_at_zero, by linarith, hg1, ?_⟩
  have h_poly_ineq_2 : (3 * approximation_constant F) ^ 3 ≤ Real.exp (3 * log_three_times_bound_plus_house F) := by
    rw [show 3 * log_three_times_bound_plus_house F = (3 : ℕ) * log_three_times_bound_plus_house F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * approximation_constant F := by
    rw [hx]
    have hμ0 : 0 ≤ approximation_constant F := by linarith
    have h1 : (scaled_convolution_partition_identity F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h_x_le_approx : x ≤ 12 * approximation_constant F ^ 2 := by nlinarith
  nlinarith

private theorem log_exp_inequality_aux (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (moller_column_decomposition : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have moller_character_formula : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have h_log_nonneg_24 : Real.log d ≤ X := (Real.log_le_iff_le_exp moller_character_formula).2 hd
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have house_pow_le_pow_house : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) moller_character_formula.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h_le_bound : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem two_pow_n_le_exp_n_algebraic_number_theory_minkowski (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_decay_inequalities (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (moller_column_decomposition : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h_log_height_nonneg_3 : 0 < X := by linarith
  have log_4_le_3 : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have log_l_bound : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have h_x_le_qx : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) h_log_height_nonneg_3.le]
  have finrank_mul_eq : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have q_ge_four : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have moller_character_formula : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have modular_difference_expression_derivative : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have h_pow_ne_zero_2 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast two_pow_n_le_exp_n_algebraic_number_theory_minkowski (l + 1)
  have z_sub_x_ne_zero : (8 : ℝ) ≤ Real.exp 3 := by
    have := two_pow_n_le_exp_n_algebraic_number_theory_minkowski 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul modular_difference_expression_derivative h_pow_ne_zero_2 (by positivity) (Real.exp_pos _).le) z_sub_x_ne_zero (by norm_num)
      (by positivity)
  have h_house_bound_11 : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have h_exp_lower_bound : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [h_house_bound_11]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left h_exp_lower_bound (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := two_pow_n_le_exp_n_algebraic_number_theory_minkowski (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) := mul_le_mul z_sub_x_ne_zero modular_difference_expression_derivative (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have h_exp_nat_mul : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h_exp_nat_mul]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) = Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have H_product_rule : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have rank_subset_le : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) rank_subset_le (by positivity)
          (by positivity)
      have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          h_pow_ne_zero_2.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul z_sub_x_ne_zero hd moller_character_formula (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem one_plus_y_le_exp {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem combined_exp_bound_le_quarter (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (moller_column_decomposition : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤ 1 / 4 := by
  set L : ℝ := (l : ℝ) with hessian_def
  have hL : (2 : ℝ) ≤ L := by rw [hessian_def]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have l_pos : (0 : ℝ) ≤ L := by linarith
  have h_log_height_nonneg_3 : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have log_l_bound : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg l_pos h_log_height_nonneg_3) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have h_x_le_qx : X ≤ Q / 4 := by
    have := mul_nonneg h_log_height_nonneg_3 (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have finrank_mul_eq : L ≤ L * X := by nlinarith
  have q_ge_four : 4 ≤ Q := by rw [hQ]; nlinarith
  have e2_intertwining : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have h_house_bound_11 : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := two_pow_n_le_exp_n_algebraic_number_theory_minkowski
  have modular_difference_expression_derivative : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have z_sub_x_ne_zero : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine one_plus_y_le_exp ?_ (by positivity)
    rw [h_house_bound_11]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have h_mem_integer_ne : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have l_ne_one : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have h_exp_eq : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have opaque_X_property_from_group_data : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have boolean_component_weight : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [h_house_bound_11]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have h_house_bound_4 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have card_lower_bound_3 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have exp_simplify : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [card_lower_bound_3, exp_simplify, h_exp_eq]
  have analytic_approx_3 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_house_bound_4
  have iterated_tower_bounds_3 : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_house_bound_4
  have implies_chain_step : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_house_bound_4
  linarith

theorem main_implication_chain_proved_algebraic_number_theory_minkowski : main_implication_chain_algebraic_number_theory_minkowski_3 := by
  intro h_intro_54 h_intro_36 hCD evaluate_at_onepoint limit_of_frobenius_twists hKC F _ _
  classical
  obtain ⟨linear_le_tower, hX1, h_diff_at_zero, h_basic_bounds, hg1, hg3⟩ := number_field_basic_bounds F
  set l := scaled_convolution_partition_identity F with hl
  set X := log_three_times_bound_plus_house F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F⌉₊ with hg
  obtain ⟨sc, c, eval2_homogeneous_scaling_compatible_embedding_lifting, hfr, hwt⟩ := h_intro_54 F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have wronskian_valuation_bounds : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have h_min_spec : 0 < G := by linarith
  obtain ⟨b_is_homogeneous, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set h_weight_pos : ℝ := Real.exp (-(Λ / 2)) with lebesgue_cover
  set exp_neg_lambda : ℝ := Real.exp (-(Λ / 4)) with h_eps_mul_le
  set h_ratio : ℝ := exp_neg_lambda / (5 * d * D + 1) with h_epsilon_4
  have hD0 : 0 < D := by positivity
  have tower_le_l : 2 ≤ l := by exact_mod_cast linear_le_tower
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨h_ineq_5, term_qtaill⟩ := log_exp_inequality_aux l X d g tower_le_l hX1 moller_column_decomposition h_diff_at_zero hg1 hg3
  obtain ⟨h_exp_decay, h_j_bound_2, one_le_lambda, rank_exp_bound, h_decay_ineq⟩ := exp_decay_inequalities l X d tower_le_l hX1 moller_column_decomposition h_diff_at_zero
  have sieve_error_bound_3 := combined_exp_bound_le_quarter l X d g tower_le_l hX1 moller_column_decomposition h_diff_at_zero hg1 hg3
  obtain ⟨s', log_height_bound_12, hs'⟩ := h_intro_36 F (fun i => tensor_table_evaluate sc (c i)) G D exp_neg_lambda wronskian_valuation_bounds ⟨b_is_homogeneous, b', hb, hb'⟩ h_ineq_5
    (Real.exp_pos _) h_exp_decay
  let S : Set F := {h | integral_trace_condition_algebraic_number_theory_minkowski_2 (fun i => tensor_table_evaluate sc (c i)) h ∧
    approximation_by_integral_element_algebraic_number_theory_minkowski_2 (fun i => tensor_table_evaluate sc (c i)) ((s' : F) * h) h_ratio}
  have h_pos_11 : 0 < h_ratio := by positivity
  obtain ⟨a, ha0, homogeneous_degree, haS⟩ := hCD F S D exp_neg_lambda (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast       Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := approx_bound_sum (s' : F) h_ratio t fun x hx => ht hx
    refine hs' _ h1 (approx_bound_monotone_trace_dual_basis_house_bound h2 ?_)
    rw [h_epsilon_4, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have h_house_le_exp : house ((a : 𝓞 F) : F) ≤ Real.exp A := homogeneous_degree.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨list_to_fin_function, htf, h_evaluate_at_one⟩ := evaluate_at_onepoint F a A ha0 h_house_le_exp
  have h_mul_le_9 : log_three_times_bound_plus_house F + Real.log (2 * G) ≤ A := term_qtaill
  obtain ⟨sc_inv_lam_pow_c, hti, frobenius_limit⟩ := limit_of_frobenius_twists F (fun i => tensor_table_evaluate sc (c i)) G a A wronskian_valuation_bounds ⟨b_is_homogeneous, b', hb, hb'⟩ ha0 h_house_le_exp h_mul_le_9
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) list_to_fin_function) sc_inv_lam_pow_c
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have h_section_eq : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have h_s_eq_fin_measurable : ∀ j, s (e₃ j) = list_to_fin_function j := fun j => by simp [s, e₃]
  have h_s_eq : ∀ j, s (e₄ j) = sc_inv_lam_pow_c j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set ultrametric_germ_davenport : ℝ := Real.exp (200 * l * X) with sum_nonneg_2
  have h_davenport_ge_one : 1 ≤ ultrametric_germ_davenport := Real.one_le_exp (by positivity)
  have h_approx_cond_3 : ∀ i, house ((s i : 𝓞 F) : F) ≤ ultrametric_germ_davenport := by
    have h_le_bound : 0 ≤ (l : ℝ) * X := by positivity
    have h_log_two_le_log_x : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right linear_le_tower (by linarith only [hX1])
    have idempotent_commutes_with_a : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [linear_le_tower]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (eval2_homogeneous_scaling_compatible_embedding_lifting i).1.trans (hg3.trans (Real.exp_le_exp.2 idempotent_commutes_with_a))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact log_height_bound_12.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [h_le_bound]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc approximation_constant F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right h_basic_bounds (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ ultrametric_germ_davenport := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_log_two_le_log_x, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_le_bound]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set matrix_entry_bound_diophantine_approximation_bounds_7 : ℝ := ultrametric_germ_davenport ^ (l + 1 + 1 + 3 * l + (l + 1)) with h_house_bound_11
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, h_approx_cond_3, ?_⟩
  have valuation_compat_2 : 0 ≤ C := by positivity
  refine integral_basis_main_estimate s sc e₁ h_section_eq c G h_min_spec hc b' hb hb' h_weight_pos C matrix_entry_bound_diophantine_approximation_bounds_7 Λ (Real.exp_pos _) valuation_compat_2
    (house_bound_power_trace_dual_basis_house_bound s ultrametric_germ_davenport h_davenport_ge_one h_approx_cond_3) ?_ h_j_bound_2 hKC one_le_lambda rank_exp_bound
  intro Y ξ η h_cc_nonzero h_eta_7 hξ
  obtain ⟨h, h_bounded_poly, h_denom_bound_3⟩ := trace_approximation_existence s sc e₁ h_section_eq c G h_min_spec hc b' hb hb' Y ξ η h_cc_nonzero hξ
  have hnd := approximation_bound_with_house s sc e₁ h_section_eq k₂ hk₂ c G h_min_spec hc b' hb hb' b_is_homogeneous Y ξ η C h_cc_nonzero valuation_compat_2 hξ h h_denom_bound_3
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨h_bounded_poly, approx_bound_monotone_trace_dual_basis_house_bound hnd (by
    refine le_trans ?_ h_decay_ineq
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul h_eta_7 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg valuation_compat_2 hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have neg_varpi_le_xi : ∀ J, |((Algebra.trace ℚ F (h * (subset_product_x s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * matrix_entry_bound_diophantine_approximation_bounds_7) := by
    intro J
    have h1 := h_denom_bound_3 ((subset_product_x s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := house_bound_power_trace_dual_basis_house_bound s ultrametric_germ_davenport h_davenport_ge_one h_approx_cond_3 J
    calc _ ≤ |((Algebra.trace ℚ F (h * (subset_product_x s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y ((subset_product_x s ∅ J : 𝓞 F) : F)| +
          |Y ((subset_product_x s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * matrix_entry_bound_diophantine_approximation_bounds_7 + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg h_cc_nonzero valuation_compat_2)))) ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * matrix_entry_bound_diophantine_approximation_bounds_7) := by ring
  refine ⟨h, near_integer_trace_implies_condition h fun x => ?_, h_denom_bound_3⟩
  obtain ⟨m, hm⟩ := trace_approximation_error_bound s sc e₁ h_section_eq list_to_fin_function e₃ h_s_eq_fin_measurable sc_inv_lam_pow_c e₄ h_s_eq hdisj c G h_min_spec hc b'
    hb b_is_homogeneous h h_bounded_poly ξ (η * (1 + C * matrix_entry_bound_diophantine_approximation_bounds_7)) neg_varpi_le_xi a exp_neg_lambda hδ (2 ^ l * (Real.exp A + 2)) matrix_entry_bound_diophantine_approximation_bounds_7
    (Real.exp (10 * l * A)) h_evaluate_at_one (fun J => (house_bound_power_trace_dual_basis_house_bound list_to_fin_function ultrametric_germ_davenport h_davenport_ge_one (fun j => h_s_eq_fin_measurable j ▸ h_approx_cond_3 (e₃ j)) J).trans
      (pow_le_pow_right₀ h_davenport_ge_one (by omega)))
    frobenius_limit x
  refine ⟨m, hm.trans (le_trans ?_ sieve_error_bound_3)⟩
  have eta_scaled_le : η * (1 + C * matrix_entry_bound_diophantine_approximation_bounds_7) ≤ h_weight_pos * (1 + C * matrix_entry_bound_diophantine_approximation_bounds_7) :=
    mul_le_mul_of_nonneg_right h_eta_7 (by positivity)
  have h_poly_coeff_nonneg : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end bounded_height_framework.algebraic_number_theory_minkowski
