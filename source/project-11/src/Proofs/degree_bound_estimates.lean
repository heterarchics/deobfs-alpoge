import Proofs.reindex_coefficient_bounds

section
noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework MvPolynomial polynomial_norm_bounds
section Field
variable {F : Type} [Field F] [NumberField F]

private theorem eval_of_constructed_poly_is_zero {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (h_lift_growth_bound : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (psi_alpha : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ squared_growth_rate_bound N t * ∑ j, B g.1 i j * y b j = psi_alpha g ^ (g.2 i : ℕ) * y' (g, i,
        b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, psi_alpha g' ^ sum_adjusted_bound N q t g' = (M : 𝓞 F) ^ triple_product_height_and_lattice_definitions N q t)
    (h₁ : (M₀ : 𝓞 F) * eval_weighted_map y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (eval_weighted_map y j₂ + (pair_element : 𝓞 F) * eval_weighted_map y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : variable_sum_type N q d (squared_growth_rate_bound N t)) :
    eval (variable_assignment B h_lift_growth_bound y ε θ psi_alpha y' A a cc gg s₀ t₀) (multivariable_poly_construction N q d t (𝓞 F) B h_lift_growth_bound M M₀ pair_element j₁ j₂
        x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [multivariable_poly_construction, multivariate_polynomial_system_def, matrix_row_poly, variable_assignment]
  · simp [multivariable_poly_construction, multivariate_polynomial_system_def, variable_assignment]
  · fin_cases k
    · simp [multivariable_poly_construction, multivariate_polynomial_system_def, variable_assignment]
    · simp [multivariable_poly_construction, multivariate_polynomial_system_def, variable_assignment]
  · simp only [multivariable_poly_construction, multivariate_polynomial_system_def, matrix_row_poly, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X,
      variable_assignment]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [multivariable_poly_construction, multivariate_polynomial_system_def, group_product_poly, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
        map_pow, map_sum,
        map_prod, eval_C, eval_X, variable_assignment]
      exact sub_eq_zero.2 hA
    · simp [multivariable_poly_construction, multivariate_polynomial_system_def, variable_assignment, eval_variable_extraction, h₁]
    · simp [multivariable_poly_construction, multivariate_polynomial_system_def, variable_assignment, eval_variable_extraction, h₂]
    · simp [multivariable_poly_construction, multivariate_polynomial_system_def, variable_assignment, hb]

end Field

private theorem reciprocal_half_param_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (linear_in_d_bound N q d t : ℝ)) ∧ 1 / (2 * (linear_in_d_bound N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (linear_in_d_bound N q d t : ℝ)) * linear_in_d_bound N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (linear_in_d_bound N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ linear_in_d_bound N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem lower_bound_N_times_param {N q d t : ℕ} (hd : 1 ≤ d) : N * offset_bound_height_and_lattice_definitions N q ≤ quadratic_form_height_and_lattice_definitions N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * offset_bound_height_and_lattice_definitions N q ≤ 2 * d * N ^ 2 * offset_bound_height_and_lattice_definitions N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.le_succ _

private theorem quadratic_lower_bound_height_and_lattice_definitions (N q d t : ℕ) : 2 * d * N ^ 2 * scaled_offset N q t ≤ quadratic_form_height_and_lattice_definitions N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem linear_lower_bound_2dN {N q d t : ℕ} : 2 * d * N ≤ quadratic_form_height_and_lattice_definitions N q d t := by
  have hs : 1 ≤ scaled_offset N q t + offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  have h1 : N ≤ N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) := by ring
    _ ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.le_succ _

private theorem lower_bound_8dN_plus_8 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ bound_expression_d N q d t := by
  have hA : 2 * d * N ≤ quadratic_form_height_and_lattice_definitions N q d t := linear_lower_bound_2dN
  unfold bound_expression_d
  nlinarith [Nat.zero_le (quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t),
    Nat.zero_le (triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8))]

private theorem exponent_function_bound {N q t : ℕ} (g : index_type_q_r N q (squared_growth_rate_bound N t)) : sum_adjusted_bound N q t g ≤ triple_product_height_and_lattice_definitions N
    q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * squared_growth_rate_bound N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, squared_growth_rate_bound N t := Finset.sum_le_sum fun i _ =>
           Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * squared_growth_rate_bound N t := by simp
  unfold sum_adjusted_bound triple_product_height_and_lattice_definitions
  calc scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) - 1) - offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ scaled_offset N q t * (N * squared_growth_rate_bound N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = scaled_offset N q t * N * squared_growth_rate_bound N t := by ring

private theorem degree_bound_lower_estimate_polynomial_system_degree_bounds {N q t : ℕ} (hN : 1 ≤ N) : N * N + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t ≤ triple_product_height_and_lattice_definitions N
    q t := by
  have hs : log_bound_height_and_lattice_definitions N q + 4 ≤ offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; omega
  have hr : 0 < squared_growth_rate_bound N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN)
      (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < offset_bound_height_and_lattice_definitions N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : log_bound_height_and_lattice_definitions N q ≤ N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) :=
    le_trans (by omega : log_bound_height_and_lattice_definitions N q ≤ offset_bound_height_and_lattice_definitions N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have eval_rename_sum_inr_eq_aeval_map : N * squared_growth_rate_bound N t ≤ N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) :=
    calc N * squared_growth_rate_bound N t ≤ N * squared_growth_rate_bound N t * (N * offset_bound_height_and_lattice_definitions N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN
           hs1)
      _ = N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t) := by ring
  unfold triple_product_height_and_lattice_definitions scaled_offset
  calc N * N + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t ≤ 3 * (N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (offset_bound_height_and_lattice_definitions N q * squared_growth_rate_bound N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * offset_bound_height_and_lattice_definitions N q * (t + 1) * N * squared_growth_rate_bound N t := by ring

private theorem dimension_count_inequality (nat_seq_to_real_seq cN countable_polynomial : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤
    N) {L hh x₀ x₁ : ℝ}
    (norm_le_one_2 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ countable_polynomial N q d t u * hh) :
    1 + (N : ℝ) * N + ((linear_in_d_bound N q d t + 1 : ℕ) : ℝ) * d + (((log_bound_height_and_lattice_definitions N q : ℕ) : ℝ) * 1 + (N : ℝ) * squared_growth_rate_bound
        N t) + L +
      ((squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t : ℕ) : ℝ) * x₀ + x₁ ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u * hh := by
  have hg := degree_bound_lower_estimate_polynomial_system_degree_bounds (q := q) (t := t) hN
  have logHeight_nat_bound : N * N + (linear_in_d_bound N q d t + 1) * d + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t + 1 +
      (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) * cN N q d t u + countable_polynomial N q d t u ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold total_degree_bound_polynomial_system_degree_bounds
    nlinarith [Nat.zero_le (linear_in_d_bound N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((triple_product_height_and_lattice_definitions N q t + squared_growth_rate_bound N t + linear_in_d_bound N q d t * d + d) * countable_polynomial N q d t u),
      Nat.zero_le ((triple_product_height_and_lattice_definitions N q t + squared_growth_rate_bound N t + linear_in_d_bound N q d t * d + d + 4) * nat_seq_to_real_seq N q d t u)]
  have g_cubed_bound : ((N * N + (linear_in_d_bound N q d t + 1) * d + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t + 1 +
      (squared_growth_rate_bound N t + triple_product_height_and_lattice_definitions N q t) * cN N q d t u + countable_polynomial N q d t u : ℕ) : ℝ) ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u
          := by
    exact_mod_cast logHeight_nat_bound
  push_cast at g_cubed_bound ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((linear_in_d_bound N q d t : ℝ) + 1) * d + log_bound_height_and_lattice_definitions N q + N * squared_growth_rate_bound N t := by
      positivity
  have ceiling_quotient_formula := le_mul_of_one_le_right hC norm_le_one_2
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (squared_growth_rate_bound N t : ℝ) + triple_product_height_and_lattice_definitions N q t)
  have unit_shift_lemma := mul_le_mul_of_nonneg_right g_cubed_bound (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorial_le_exp_n_squared (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem quadratic_form_bound_by_sq {N q d t : ℕ} (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {is_good_bilinear_set : ℝ} (h_reduction_bound : (N : ℝ) ≤ is_good_bilinear_set) (h_coeff_bounded_2 : (quadratic_form_height_and_lattice_definitions N q d t : ℝ) ≤ is_good_bilinear_set) (heR : (linear_in_d_bound N q d t : ℝ) ≤ is_good_bilinear_set)
    (h_partial_choice : (bound_expression_d N q d t : ℝ) ≤ is_good_bilinear_set) (h_bound_ge_ten : 10 ≤ is_good_bilinear_set) (l : case_sum_type N q d (squared_growth_rate_bound N t)) :
    case_wise_real_value N q d t c' h' l ≤ 5 * is_good_bilinear_set ^ 2 := by
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ linear_in_d_bound N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := reciprocal_half_param_bounds N q d t
  have finrank_bound : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have zero_character_bounded_denominator : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have submatrix_from_rows : (quadratic_form_height_and_lattice_definitions N q d t : ℝ) * linear_in_d_bound N q d t ≤ is_good_bilinear_set ^ 2 := by
    rw [sq]; exact mul_le_mul h_coeff_bounded_2 heR he0 (by linarith)
  have h_set_sq_bound : is_good_bilinear_set ≤ is_good_bilinear_set ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) + 1 / (2 * linear_in_d_bound N q d t) ≤ _
    nlinarith
  · show 2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) + c' ρ i + 1 / (2 * linear_in_d_bound N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) - (scaled_offset N q t * ∑ i, c' ρ i + N * offset_bound_height_and_lattice_definitions N q) + 1 / (2 * linear_in_d_bound N q d
      t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ scaled_offset N q t := Nat.cast_nonneg _
    have inverse_in_a_prime : ((2 * d * N ^ 2 * scaled_offset N q t : ℕ) : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := by
        exact_mod_cast quadratic_lower_bound_height_and_lattice_definitions N q d t
    push_cast at inverse_in_a_prime
    have ceiling_quotient_formula := mul_le_mul_of_nonneg_left hs hl
    have h_family_bound : (0 : ℝ) ≤ (N : ℝ) * offset_bound_height_and_lattice_definitions N q := by positivity
    nlinarith
  · show (bound_expression_d N q d t : ℝ) ≤ _
    nlinarith
  · show (bound_expression_d N q d t : ℝ) ≤ _
    nlinarith
  · show (bound_expression_d N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (quadratic_form_height_and_lattice_definitions N q d t : ℝ) + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t ≤ _
      nlinarith
    · show (bound_expression_d N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (bound_expression_d N q d t : ℝ) ≤ _
      nlinarith
    · show (bound_expression_d N q d t : ℝ) ≤ _
      nlinarith

private theorem quadratic_form_bound_by {N q d t u : ℕ} (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : case_sum_type N q d (squared_growth_rate_bound N t)) : case_wise_real_value N q d t c' h' l ≤ grand_bound_to_the_eighth N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, eval_sum_result⟩ := total_degree_dominates_parameters N q d t u
  have etale_lifting_3 : 5 * total_degree_parameter N q d t u ^ 2 ≤ 20 * total_degree_parameter N q d t u ^ 4 := by
    have : total_degree_parameter N q d t u ^ 2 ≤ total_degree_parameter N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by
        norm_num)
    omega
  have h_k_le_d : 5 * (total_degree_parameter N q d t u : ℝ) ^ 2 ≤ grand_bound_to_the_eighth N q d t u := by
    exact_mod_cast etale_lifting_3.trans (degree_bound_power_inequality N q d t u)
  exact (quadratic_form_bound_by_sq hN moller_column_decomposition hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by
      exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast eval_sum_result) l).trans h_k_le_d

private theorem poly_degree_bound_by_B_pow4 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤
    B) (he : e ≤ B)
    (eval_sum_result : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N +
        N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_growth_bound_5 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_vanishing_lift : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem degree_expr_le (N q d t u : ℕ) :
    d * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 + q * d * (N * N +
        N) ≤
      grand_bound_to_the_eighth N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, eval_sum_result⟩ := total_degree_dominates_parameters N q d t u
  exact (poly_degree_bound_by_B_pow4 hN hq hd hA he eval_sum_result).trans (degree_bound_power_inequality N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem valuation_of_product_bound {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) {ψ : 𝓞 F} {psi_alpha : index_type_q_r N
    q (squared_growth_rate_bound N t) → 𝓞 F}
    (hψ : height_bound_monomial_system.log_house ψ ≤ ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J)
    (hu : ∀ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ (8 * d * N + 8) * J) :
    height_bound_monomial_system.log_house (ψ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) ≤ (bound_expression_d N q d t : ℝ) * J := by
  have hsum : ∑ g, height_bound_monomial_system.log_house (psi_alpha g ^ sum_adjusted_bound N q t g) ≤
      (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, height_bound_monomial_system.log_house (psi_alpha g ^ sum_adjusted_bound N q t g)
        ≤ ∑ _g : index_type_q_r N q (squared_growth_rate_bound N t), (triple_product_height_and_lattice_definitions N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (log_house_pow_le _ _).trans (mul_le_mul (by
              exact_mod_cast exponent_function_bound g)
            (hu g) (log_house_nonneg _) (Nat.cast_nonneg _))
      _ = (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [index_type_q_r, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, scaled_power_bound_height_and_lattice_definitions]
          push_cast
          ring
  have hle := (log_house_mul_le ψ _).trans (add_le_add hψ ((valuation_of_product_le_sum _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := reciprocal_half_param_bounds N q d t
  have hw : ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t : ℝ) +
      (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * (8 * d * N + 8) ≤ bound_expression_d N q d t := by
    unfold bound_expression_d
    push_cast
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ linear_in_d_bound N q d t := Nat.cast_nonneg _
    have submatrix_from_rows : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t := mul_nonneg h_poly_coeff_nonneg he0
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc height_bound_monomial_system.log_house (ψ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g)
      ≤ ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J +
        (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t : ℝ) +
        (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * triple_product_height_and_lattice_definitions N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (bound_expression_d N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw left_kernel_of_one_minus_eps

private theorem valuation_of_main_construction_bound {N q d t u : ℕ} (hN : 2 ≤ N) (moller_column_decomposition : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_infinite_place : InfinitePlace F → Fin q} {y : Fin (N - 1) →
        Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ
        : 𝓞 F}
    (left_kernel_of_one_minus_eps : 0 ≤ J) (hI : infinite_place_structure_polynomial_system_degree_bounds N q d t B h_infinite_place y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {psi_alpha : index_type_q_r N q (squared_growth_rate_bound N
        t) → 𝓞 F}
    {y' : index_type_q_r N q (squared_growth_rate_bound N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : index_type_q_r N q (squared_growth_rate_bound N t) → 𝓞 F} {M
        : ℤ}
    (hF : finite_place_structure_polynomial_system_degree_bounds N q d t B T a y o J psi_alpha y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {pair_element : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : local_element_structure N q d t u y o' J j₁ j₂ pair_element M₀ a' cc gg s₀ t₀ h') (l : case_sum_type N q d (squared_growth_rate_bound N t)) :
    height_bound_monomial_system.log_house (variable_assignment B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ l) ≤
      case_wise_real_value N q d t (extend_coefficients_by_zero_polynomial_system_degree_bounds num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have j_inv_cubed_eq : ((8 * d * N + 8 : ℕ) : ℝ) ≤ bound_expression_d N q d t := by
      exact_mod_cast lower_bound_8dN_plus_8 (q := q) (t := t) (by omega)
  push_cast at j_inv_cubed_eq
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show height_bound_monomial_system.log_house (y b i) ≤ 2 * J
    have z_sub_x_ne_zero : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.h_log_house_bound_8 b i]
  · exact hI.log_house_bound_5 ρ
  · show height_bound_monomial_system.log_house (ε ρ * ∑ j, B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place ρ) i j * y b j) ≤
      (2 * quadratic_form_height_and_lattice_definitions N q d t + extend_coefficients_by_zero_polynomial_system_degree_bounds num c ρ i + 1 / (2 * linear_in_d_bound N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [index_map_roundtrip hI.inj, reindex_map_at_indexed_place hI.inj]
      exact hI.log_house_bound_7 w i b
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero, reindex_map_at_unindexed_place c hρ, add_zero]
      exact mul_nonneg (by positivity) left_kernel_of_one_minus_eps
  · show height_bound_monomial_system.log_house (ε ρ * θ) ≤
      (3 * quadratic_form_height_and_lattice_definitions N q d t - (scaled_offset N q t * ∑ i, extend_coefficients_by_zero_polynomial_system_degree_bounds num c ρ i + N * offset_bound_height_and_lattice_definitions N q) + 1 / (2 * linear_in_d_bound N q d
          t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [reindex_map_at_indexed_place hI.inj]
      exact hI.log_house_bound_10 w
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero]
      simp only [reindex_map_at_unindexed_place c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * offset_bound_height_and_lattice_definitions N q : ℕ) : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := by
          exact_mod_cast lower_bound_N_times_param (t := t) moller_column_decomposition
      push_cast at hA
      have t0 := (reciprocal_half_param_bounds N q d t).1
      have h_poly_coeff_nonneg : (0 : ℝ) ≤ quadratic_form_height_and_lattice_definitions N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) left_kernel_of_one_minus_eps
  · show height_bound_monomial_system.log_house (psi_alpha g) ≤ (bound_expression_d N q d t : ℝ) * J
    exact (hF.h_log_house_bound_12 g).trans (mul_le_mul_of_nonneg_right j_inv_cubed_eq left_kernel_of_one_minus_eps)
  · exact hF.log_house_bound_2 x
  · exact hF.log_house_bound_11 g
  · fin_cases k
    · exact hI.log_house_bound_13
    · exact hI.h_log_house_bound_2
    · exact valuation_of_product_bound (by omega) left_kernel_of_one_minus_eps hI.h_log_house_bound_2 hF.h_log_house_bound_12
    · exact hP.log_house_bound_8
    · exact hP.log_house_bound_4
    · exact hP.log_house_bound_9
    · exact hP.log_house_bound_3
    · exact hP.log_house_le_bound

private theorem det_bound_by_log_of_norm {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    height_bound_monomial_system.log_house (B f).det ≤ (N : ℝ) * N + N * Real.log (max_house_of_matrix_entries B) := by
  have h_alg_indep_apply : 0 < max_house_of_matrix_entries B := lt_of_lt_of_le one_pos (max_norm_ge_one B)
  have nonvanishing_log_representation : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (max_norm_ge_one B)
  refine valuation_le_log_house _ (by positivity) ?_
  have h := polynomial_norm_bounds.house_det_bound_house_height_properties (B f) (fun i j => house_le_matrix_norm B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (max_house_of_matrix_entries B)) N, Real.exp_log h_alg_indep_apply]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_n_squared N) (pow_nonneg h_alg_indep_apply.le _)

end Field

theorem diophantine_approximation_main_result_polynomial_system_degree_bounds : diophantine_approximation_prop_polynomial_system_degree_bounds := by
  intro nat_seq_to_real_seq cN countable_polynomial limit_of_frobenius_twists evaluate_at_onepoint h_intro_11 h_main_hypothesis_3 h_eighth_param nat_le_mul_height N q d t u hN F _ _ hd B det_bound_divisibility T h_infinite_place main_upper_bound_expression y hli c a
      J hc1 norm_inv_two_complex_le_one
    height_bound_bilinear iterated_tower_bounds_2 h_log_bound_20 add_order_eq_n hinf hfin hvol left_kernel_of_one_minus_eps ξ hξ h_intro_21 h_y_property
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (max_norm_ge_one B)
  have norm_le_one_2 : 1 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have l_le_l_plus_kq : Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B - 1 := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have hY : nat_seq_to_real_seq N q d t u + cN N q d t u + countable_polynomial N q d t u + 1 ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold total_degree_bound_polynomial_system_degree_bounds; exact Nat.le_mul_of_pos_left _ (by positivity)
  have coord_projection_conv : 4 ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold total_degree_bound_polynomial_system_degree_bounds
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u → (k : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) left_kernel_of_one_minus_eps
  have conjecture_main_2 : 4 ≤ J := by
    have h_complexity_bound : (4 : ℝ) ≤ total_degree_bound_polynomial_system_degree_bounds nat_seq_to_real_seq cN countable_polynomial N q d t u := by exact_mod_cast coord_projection_conv
    nlinarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := limit_of_frobenius_twists N q d t u hN F hd B det_bound_divisibility h_infinite_place y hli c J hc1 norm_inv_two_complex_le_one hinf (hcF _ (by
      omega))
  obtain ⟨psi_alpha, y', A, M, hF⟩ :=
    evaluate_at_onepoint N q d t u hN F hd B det_bound_divisibility T main_upper_bound_expression y hli a J height_bound_bilinear iterated_tower_bounds_2 h_log_bound_20 add_order_eq_n hfin hI.h_log_house_bound_8 (hcF _ (by
        omega))
  obtain ⟨j₁, j₂, pair_element, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_intro_11 N q d t u hN F hd B y hli J hI.h_log_house_bound_8 (hcF _ (by omega)) ξ hξ h_intro_21 h_y_property
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have transition_matrix_existence : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_nonneg_5 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos transition_matrix_existence.le hneg.le
    linarith [hP.h_pos]
  have pow_le_house_pow : bounded_height_framework.negation_vector M ≤ J := hF.negation_vector_le_2.trans (hcF _ (by omega))
  have next_witness : bounded_height_framework.negation_vector M₀ ≤ J := hP.negation_le.trans (hcF _ (by omega))
  have hsize := valuation_of_main_construction_bound hN moller_column_decomposition j_squared_eq_neg_one hI hF hP
  refine ⟨variable_assignment B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀, index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place,
      M, M₀, pair_element, j₁, j₂,
    extend_coefficients_by_zero_polynomial_system_degree_bounds num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      tuple_2 := reindex_map_bounds num hc1 norm_inv_two_complex_le_one
      hb := h_nonneg_5
      discriminant_valuation_bound_lex_gamma_valuation_homomorphism := hP.discriminant_valuation_bound_lex_gamma_valuation_homomorphism
      nonsingular_implies_nonzero_entry := hP.nonsingular_implies_nonzero_entry
      index_to_variable := ?_
      ne := ?_
      small := ?_ }
  · exact eval_of_constructed_poly_is_zero B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ M M₀ pair_element j₁ j₂
      hF.matrix_eq_relation hF.sum_product_eq
      hP.bounded_homogeneous_vanishing hP.cross_annihilation_identity hP.ideal_contains_constant_nonzero
  · intro x m
    refine valuation_le_log_house _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_poly_house_sum_house_and_log_height_properties _ m).trans ((norm_of_main_poly_bound hN B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place) M M₀ pair_element
        hP.discriminant_valuation_bound_lex_gamma_valuation_homomorphism j₁ j₂ x).trans
      ((complexity_bound_exponential_upper (by omega) B M M₀).trans (Real.exp_le_exp.2
        (dimension_count_inequality nat_seq_to_real_seq cN countable_polynomial (by omega) norm_le_one_2 l_le_l_plus_kq hF.negation_vector_le_2 hP.negation_le))))
  · exact quadratic_form_bound_by hN moller_column_decomposition (reindex_map_bounds num hc1 norm_inv_two_complex_le_one) h_nonneg_5 hP.h_le
  · have h_k_le_d : ∀ n : ℕ, n ≤ grand_bound_to_the_eighth N q d t u → (n : ℝ) * J ≤ grand_bound_to_the_eighth N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) j_squared_eq_neg_one
    obtain ⟨hNB, -, d_le_b, -, -, hwB, eval_sum_result⟩ := total_degree_dominates_parameters N q d t u
    have diagonal_neg_x : d * bound_expression_d N q d t ≤ grand_bound_to_the_eighth N q d t u := by
      have := degree_bound_power_inequality N q d t u
      have h2 : d * bound_expression_d N q d t ≤ total_degree_parameter N q d t u * total_degree_parameter N q d t u := Nat.mul_le_mul d_le_b hwB
      have h3 : total_degree_parameter N q d t u * total_degree_parameter N q d t u ≤ total_degree_parameter N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have term_vblmqd : 2 * d * N ≤ grand_bound_to_the_eighth N q d t u := by
      have := degree_bound_power_inequality N q d t u
      have h2 : d * N ≤ total_degree_parameter N q d t u * total_degree_parameter N q d t u := Nat.mul_le_mul d_le_b hNB
      have h3 : total_degree_parameter N q d t u * total_degree_parameter N q d t u ≤ total_degree_parameter N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : variable_assignment B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ (select_variable_by_index 0) =
          (∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g := rfl
      rw [hz]
      have hφ : height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) ≤ (bound_expression_d N q d t
          : ℝ) * J :=
        hsize (case_sum_type.constant_2)
      have psi_zero_eq : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2
          hI.seminorm_nonvanishing
      have hu0 : ∀ g, Algebra.norm ℤ (psi_alpha g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.unit_val_ne_zero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) :
          ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (psi_alpha g) : ℤ) : ℝ) ^ sum_adjusted_bound N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) : ℝ)| +
          ∑ g, (sum_adjusted_bound N q t g : ℝ) * Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)| ≤
          bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t
              g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_height _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast psi_zero_eq)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_main_hypothesis_3 N q d t u _ _ _ _ _ J hN moller_column_decomposition (by linarith) hvol hI.height_expr hF.power_param hsum⟩
      calc bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g))
          ≤ d * height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ * ∏ g, psi_alpha g ^ sum_adjusted_bound N q t g) := (nat_le_mul_height d F
              hd _).1
        _ ≤ d * ((bound_expression_d N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * bound_expression_d N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_k_le_d _ diagonal_neg_x
    | succ j =>
      have hz : variable_assignment B (index_map_via_inverse_polynomial_system_degree_bounds num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ (select_variable_by_index (j +
          1)) = cc := rfl
      rw [hz]
      have h_const_rank : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.cc_ne_zero
      refine ⟨?_, h_eighth_param N q d t u h' _ J hN moller_column_decomposition (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_height _)) (j + 1) (by omega) hj⟩
      have finrank_bound : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) j_squared_eq_neg_one
      calc bounded_height_framework.negation_vector (Algebra.norm ℤ cc) ≤ d * height_bound_monomial_system.log_house cc := (nat_le_mul_height d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.log_house_bound_4.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_k_le_d _ term_vblmqd
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M
      * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.m_ne_zero)
        hP.m_zero_neq) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.seminorm_nonvanishing
    · exact Algebra.norm_ne_zero_iff.2 hP.g_nonzero
    · exact Algebra.norm_ne_zero_iff.2 hP.cc_ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (det_bound_divisibility f)
  · show bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm
      ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ grand_bound_to_the_eighth N q d t u * J
    have h1 := polynomial_norm_bounds.abs_log_mul_le_add (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := polynomial_norm_bounds.abs_log_mul_le_add (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := polynomial_norm_bounds.abs_log_mul_le_add (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc) M
    have h4 := polynomial_norm_bounds.abs_log_mul_le_add (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ) * Algebra.norm ℤ
        gg) (Algebra.norm ℤ cc)
    have h5 := polynomial_norm_bounds.abs_log_mul_le_add (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ)) (Algebra.norm ℤ
        gg)
    have reduction_coordinate_height_dichotomy := abs_product_le_sum_abs Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have finrank_bound : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
    obtain ⟨-, -, t2⟩ := reciprocal_half_param_bounds N q d t
    have exponential_size_bound : bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ linear_in_d_bound N q d t * θ)) ≤
        d * ((2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J) := by
      refine (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.h_log_house_bound_2.trans ?_) moller_character_formula)
      refine mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one
      nlinarith
    have product_le_exponential : bounded_height_framework.negation_vector (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.log_house_bound_9 moller_character_formula)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have card_le_two_pow_threshold : bounded_height_framework.negation_vector (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.log_house_bound_4.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) j_squared_eq_neg_one)) moller_character_formula)
    have length_le_diam : Real.log (max_house_of_matrix_entries B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have poly_struct_invariance : ∑ f, bounded_height_framework.negation_vector (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, bounded_height_framework.negation_vector (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (nat_le_mul_height d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((det_bound_by_log_of_norm B f).trans (by
                have := mul_le_mul_of_nonneg_left length_le_diam (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) moller_character_formula)
        _ = _ := by simp
    have k_div_r_nonneg : (d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ grand_bound_to_the_eighth N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (degree_expr_le N q d t u)
      have e : ((d * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N
              q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right k_div_r_nonneg j_squared_eq_neg_one
    linarith only [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, poly_struct_invariance, pow_le_house_pow, next_witness, e1, e2]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
