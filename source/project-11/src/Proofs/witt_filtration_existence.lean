import Proofs.reindexed_coefficient_encoding

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework MvPolynomial polynomial_norm_bounds polynomial_system_degree_bounds.polynomial_norm_bounds

theorem main_proposition_proof : main_existence_proposition_witt_vector_filtration_2 := by
  intro nat_seq_to_real_seq cN countable_polynomial limit_of_frobenius_twists evaluate_at_onepoint h_intro_11 h_main_hypothesis_3 h_eighth_param nat_le_mul_height N q d t u hN F _ _ hd B det_bound_divisibility T h_infinite_place main_upper_bound_expression y hli c a
      J hc1 norm_inv_two_complex_le_one
    height_bound_bilinear iterated_tower_bounds_2 h_log_bound_20 add_order_eq_n hinf hfin hvol left_kernel_of_one_minus_eps h_case ξ hξ h_intro_21 h_y_property
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg (max_norm_ge_one B)
  have norm_le_one_2 : 1 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have l_le_l_plus_kq : Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B - 1 := by unfold discriminant_log_bound_height_and_lattice_definitions_3; linarith
  have hY : nat_seq_to_real_seq N q d t u + cN N q d t u + countable_polynomial N q d t u + 1 ≤ combined_exponent_bound_witt_vector_filtration_2 nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold combined_exponent_bound_witt_vector_filtration_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have coord_projection_conv : 4 ≤ combined_exponent_bound_witt_vector_filtration_2 nat_seq_to_real_seq cN countable_polynomial N q d t u := by
    unfold combined_exponent_bound_witt_vector_filtration_2
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ combined_exponent_bound_witt_vector_filtration_2 nat_seq_to_real_seq cN countable_polynomial N q d t u → (k : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) left_kernel_of_one_minus_eps
  have conjecture_main_2 : 4 ≤ J := by
    have h_complexity_bound : (4 : ℝ) ≤ combined_exponent_bound_witt_vector_filtration_2 nat_seq_to_real_seq cN countable_polynomial N q d t u := by exact_mod_cast coord_projection_conv
    nlinarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := limit_of_frobenius_twists N q d t u hN F hd B det_bound_divisibility h_infinite_place y hli c J hc1 norm_inv_two_complex_le_one hinf
      (hcF _ (by omega))
  obtain ⟨psi_alpha, y', A, M, hF⟩ :=
    evaluate_at_onepoint N q d t u hN F hd B det_bound_divisibility T main_upper_bound_expression y hli a J height_bound_bilinear iterated_tower_bounds_2 h_log_bound_20 add_order_eq_n hfin hI.h_log_house_bound_8
        (hcF _ (by omega)) h_case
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
  have hsize := main_height_estimate_witt_vector_filtration_2 hN moller_column_decomposition j_squared_eq_neg_one hI hF hP
  refine ⟨witt_vector_variable_encoding (t := t) B (index_map_via_inverse_witt_vector_filtration_2 num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀,
      index_map_via_inverse_witt_vector_filtration_2 num h_infinite_place, M, M₀, pair_element, j₁, j₂,
    reindexed_coefficient_map num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      tuple_2 := reindexed_coefficient_bounded num hc1 norm_inv_two_complex_le_one
      hb := h_nonneg_5
      discriminant_valuation_bound_lex_gamma_valuation_homomorphism := hP.discriminant_valuation_bound_lex_gamma_valuation_homomorphism
      nonsingular_implies_nonzero_entry := hP.nonsingular_implies_nonzero_entry
      index_to_variable := ?_
      ne := ?_
      small := ?_ }
  · exact main_vanishing_identity_witt_vector_filtration_2 (t := t) B (index_map_via_inverse_witt_vector_filtration_2 num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ M M₀ pair_element
        j₁ j₂ hF.matrix_eq_relation hF.sum_product_eq
      hP.bounded_homogeneous_vanishing hP.cross_annihilation_identity hP.ideal_contains_constant_nonzero
  · intro x m
    refine valuation_le_log_house _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_poly_house_sum_house_and_log_height_properties _ m).trans ((bound_by_auxiliary_expression hN B
        (index_map_via_inverse_witt_vector_filtration_2 num h_infinite_place) M M₀ pair_element hP.discriminant_valuation_bound_lex_gamma_valuation_homomorphism j₁ j₂ x).trans
      ((lower_bound_by_exponential (by omega) B M M₀).trans (Real.exp_le_exp.2
        (degree_polynomial_upper_bound nat_seq_to_real_seq cN countable_polynomial (by omega) norm_le_one_2 l_le_l_plus_kq hF.negation_vector_le_2 hP.negation_le))))
  · exact log_height_bound_by_complexity hN moller_column_decomposition (reindexed_coefficient_bounded num hc1 norm_inv_two_complex_le_one) h_nonneg_5 hP.h_le
  · have h_k_le_d : ∀ n : ℕ, n ≤ grand_bound_to_the_eight N q d t u → (n : ℝ) * J ≤ grand_bound_to_the_eight N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) j_squared_eq_neg_one
    obtain ⟨hNB, -, d_le_b, -, -, hwB, eval_sum_result⟩ := degree_bound_dominates_parameters_witt_vector_filtration_2 N q d t u
    have diagonal_neg_x : d * composite_bound_expression_witt_vector_filtration_2 N q d t ≤ grand_bound_to_the_eight N q d t u := by
      have := degree_bound_fourth_power_inequality N q d t u
      have h2 : d * composite_bound_expression_witt_vector_filtration_2 N q d t ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u * degree_bound_polynomial_witt_vector_filtration_2 N q d t u := Nat.mul_le_mul d_le_b hwB
      have h3 : degree_bound_polynomial_witt_vector_filtration_2 N q d t u * degree_bound_polynomial_witt_vector_filtration_2 N q d t u ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have term_vblmqd : 2 * d * N ≤ grand_bound_to_the_eight N q d t u := by
      have := degree_bound_fourth_power_inequality N q d t u
      have h2 : d * N ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u * degree_bound_polynomial_witt_vector_filtration_2 N q d t u := Nat.mul_le_mul d_le_b hNB
      have h3 : degree_bound_polynomial_witt_vector_filtration_2 N q d t u * degree_bound_polynomial_witt_vector_filtration_2 N q d t u ≤ degree_bound_polynomial_witt_vector_filtration_2 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : witt_vector_variable_encoding (t := t) B (index_map_via_inverse_witt_vector_filtration_2 num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀ (select_variable_index 0) =
          (∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ * ∏ g, psi_alpha g ^ diff_times_count N q t := rfl
      rw [hz]
      have hφ : height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ * ∏ g, psi_alpha g ^ diff_times_count N q t) ≤
          (composite_bound_expression_witt_vector_filtration_2 N q d t : ℝ) * J :=
        hsize (index_type_injections.constant_2)
      have psi_zero_eq : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.seminorm_nonvanishing
      have hu0 : ∀ g, Algebra.norm ℤ (psi_alpha g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.unit_val_ne_zero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ * ∏ g, psi_alpha g ^ diff_times_count N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (psi_alpha g) : ℤ) : ℝ) ^ diff_times_count N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) : ℝ)| +
          ∑ g, (diff_times_count N q t : ℝ) * Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)| ≤
          bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ * ∏ g, psi_alpha g ^ diff_times_count N q t)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_height _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast psi_zero_eq)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_main_hypothesis_3 N q d t u _ _ _ _ _ J hN moller_column_decomposition (by linarith) hvol hI.height_expr hF.power_param hsum⟩
      calc bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ * ∏ g, psi_alpha g ^ diff_times_count N q t))
          ≤ d * height_bound_monomial_system.log_house ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ * ∏ g, psi_alpha g ^ diff_times_count N q t) := (nat_le_mul_height d F hd _).1
        _ ≤ d * ((composite_bound_expression_witt_vector_filtration_2 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * composite_bound_expression_witt_vector_filtration_2 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_k_le_d _ diagonal_neg_x
    | succ j =>
      have hz : witt_vector_variable_encoding (t := t) B (index_map_via_inverse_witt_vector_filtration_2 num h_infinite_place) y ε θ psi_alpha y' A a' cc gg s₀ t₀
          (select_variable_index (j + 1)) = cc := rfl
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
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.m_ne_zero)
        hP.m_zero_neq) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.seminorm_nonvanishing
    · exact Algebra.norm_ne_zero_iff.2 hP.g_nonzero
    · exact Algebra.norm_ne_zero_iff.2 hP.cc_ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (det_bound_divisibility f)
  · show bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ grand_bound_to_the_eight N q d t u * J
    have h1 := polynomial_system_degree_bounds.polynomial_norm_bounds.abs_log_mul_le_add
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := polynomial_system_degree_bounds.polynomial_norm_bounds.abs_log_mul_le_add
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := polynomial_system_degree_bounds.polynomial_norm_bounds.abs_log_mul_le_add
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := polynomial_system_degree_bounds.polynomial_norm_bounds.abs_log_mul_le_add
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := polynomial_system_degree_bounds.polynomial_norm_bounds.abs_log_mul_le_add (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ))
        (Algebra.norm ℤ gg)
    have reduction_coordinate_height_dichotomy := polynomial_system_degree_bounds.polynomial_norm_bounds.abs_product_le_sum_abs Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have finrank_bound : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
    obtain ⟨-, -, t2⟩ := reciprocal_bound_in_unit_interval N q d t
    have exponential_size_bound : bounded_height_framework.negation_vector (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ scaled_product_param N q d t * θ)) ≤
        d * ((2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) * J) := by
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
    have k_div_r_nonneg : (d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ grand_bound_to_the_eight N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (degree_expression_upper_bound N q d t u)
      have e : ((d * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 1 + 2 * quadratic_form_height_and_lattice_definitions N q d t) +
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

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
