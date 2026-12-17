import Proofs.graded_ideal_filtration
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework filtration_product_bounds

theorem dimension_bound_chain {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * degree_bound_exponent_height_and_lattice_definitions N q d t ≤ grand_bound_to_the_eighth N q d t u ∧
    d * (bound_expression_a N q d t + degree_bound_exponent_height_and_lattice_definitions N q d t) ≤ grand_bound_to_the_eighth N q d t u ∧
    d * (bound_expression_a N q d t + scaled_cubic N q d t + degree_bound_exponent_height_and_lattice_definitions N q d t) + d * degree_bound_total N (power_of_four_bound N q t) (scaled_cubic N q d
        t) +
      d * bound_expression_b N q d t ≤ half_of_bound N q d t u ∧
    d * ((N + 1) * bound_expression_b N q d t) + d * (bound_expression_a N q d t + bound_expression_b N q d t) ≤ half_of_bound N q d t u ∧
    bound_expression_b N q d t ≤ grand_bound_to_the_eighth N q d t u ∧ squared_growth_rate_bound N t ≤ grand_bound_to_the_eighth N q d t u ∧ 1 ≤ grand_bound_to_the_eighth N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + power_of_four_bound N q t + squared_growth_rate_bound N t + quadratic_form_height_and_lattice_definitions N q d t + bound_expression_a N q d t +
      linear_in_d_bound N q d t + triple_product_height_and_lattice_definitions N q t +
    scaled_cubic N q d t + bound_expression_b N q d t + bound_expression_c N q d t u + recursive_sequence_height_and_lattice_definitions N q d t u (d + 1) + recurrence_term N q d t u (d +
        1) +
    bound_expression_d N q d t + scaled_power_bound_height_and_lattice_definitions N q t + 10 := ⟨_, rfl⟩
  have hk : grand_bound_to_the_eighth N q d t u = S ^ 8 := by rw [hS]; rfl
  have degree_le_x : half_of_bound N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_s_ge_ten : 10 ≤ S := by omega
  have h_contradiction : N ≤ S := by omega
  have h_sum_in_span : d ≤ S := by omega
  have hTS : bound_expression_a N q d t ≤ S := by omega
  have h_last_hyp_2 : scaled_cubic N q d t ≤ S := by omega
  have h_kappa_le_s : bound_expression_b N q d t ≤ S := by omega
  have h_mem_filter_2 : power_of_four_bound N q t ≤ S := by omega
  have hrS : squared_growth_rate_bound N t ≤ S := by omega
  have hA1 : 1 ≤ quadratic_form_height_and_lattice_definitions N q d t := by unfold quadratic_form_height_and_lattice_definitions; omega
  have norm_inv_two_complex_le_one : bound_expression_a N q d t * (linear_in_d_bound N q d t + 1) ≤ bound_expression_c N q d t u := by
    unfold bound_expression_c
    have h1 : bound_expression_a N q d t * (linear_in_d_bound N q d t + 1) ≤
        2 * bound_expression_a N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + bound_expression_a N q d t +
          2 * bound_expression_b N q d t * N := by
      have witness_exists_2 : linear_in_d_bound N q d t ≤ 2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t := by
        have : linear_in_d_bound N q d t ≤ quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : bound_expression_a N q d t * (linear_in_d_bound N q d t + 1) ≤
          bound_expression_a N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + bound_expression_a N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ witness_exists_2) _
      have cover_refinement : bound_expression_a N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) ≤
          2 * bound_expression_a N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : bound_expression_a N q d t * (linear_in_d_bound N q d t + 1) + scaled_cubic N q d t + triple_product_height_and_lattice_definitions N q t + scaled_power_bound_height_and_lattice_definitions N q t + 4 ≤ S
      := by omega
  have h_product_bound : degree_bound_exponent_height_and_lattice_definitions N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : degree_bound_total N (power_of_four_bound N q t) (scaled_cubic N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : degree_bound_base (power_of_four_bound N q t) (scaled_cubic N q d t) = bound_expression_b N q d t := rfl
    unfold degree_bound_total
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h_contradiction) (by omega)) (by omega)
  have h_pow_inequality : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h_s_ge_ten
  have ten_cubed_le_pow4 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h_s_ge_ten
  have h_sq_le_cube : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h_s_ge_ten
  have h_pow_bound_2 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h_s_ge_ten 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have valuation_subring_integrality_6 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * degree_bound_exponent_height_and_lattice_definitions N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_sum_in_span h_product_bound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (bound_expression_a N q d t + degree_bound_exponent_height_and_lattice_definitions N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_sum_in_span (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [degree_le_x, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (bound_expression_a N q d t + scaled_cubic N q d t + degree_bound_exponent_height_and_lattice_definitions N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_sum_in_span (by omega)
    have h2 : d * degree_bound_total N (power_of_four_bound N q t) (scaled_cubic N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul h_sum_in_span homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have h3 : d * bound_expression_b N q d t ≤ S * S := Nat.mul_le_mul h_sum_in_span h_kappa_le_s
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [degree_le_x, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * bound_expression_b N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_sum_in_span (Nat.mul_le_mul (by omega) h_kappa_le_s)
    have h2 : d * (bound_expression_a N q d t + bound_expression_b N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_sum_in_span (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact h_kappa_le_s.trans valuation_subring_integrality_6
  · rw [hk]; exact hrS.trans valuation_subring_integrality_6
  · rw [hk]; exact (by omega : 1 ≤ S).trans valuation_subring_integrality_6

section h_section_2
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

omit [Fact p.Prime] in
private theorem derivation_constant_zero {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : map_stab p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem map_rename_commutes_polynomial_system_degree_bounds {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : case_sum_type N q d (squared_growth_rate_bound N t) => (l, i)) (minor_det_poly (N := N) (q := q) (d := d) (r₁
        := squared_growth_rate_bound N t) R j)) =
      signed_determinant_polynomial K (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j := by
  rw [minor_det_poly, signed_determinant_polynomial, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem ideal_membership_pair (commutator_in_r : frobenius_constant_coeff_ideal_membership_polynomial_system_degree_bounds) (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ grand_bound_to_the_eighth N q d t u) :
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C (M₀ :
             probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N
                 t)), i)) j₁ -
             X (case_sum_type.g, i) * X (case_sum_type.a, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
               (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) ∧
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C (M₀ :
             probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N
                 t)), i)) j₂ +
             C (pair_element : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                 (squared_growth_rate_bound N t)), i)) j₁) - X (case_sum_type.g, i) * X (case_sum_type.var_four, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound
                     N q t + 1) (grand_bound_to_the_eighth N q d t u)
               (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) := by
  have key := fun x => commutator_in_r N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [multivariable_poly_construction, multivariate_polynomial_system_def, map_rename_commutes_polynomial_system_degree_bounds]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [multivariable_poly_construction, multivariate_polynomial_system_def, map_rename_commutes_polynomial_system_degree_bounds]

end h_section_2

section h_section_5
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem homogeneous_frobenius_bound (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C (M₀
        : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N
            t)), i)) j₁ - X (case_sum_type.g, i) * X (case_sum_type.a, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t +
                1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)))
    (norm_inv_two_real_le_one : map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (C (M₀
        : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound
            N t)), i)) j₂ + C (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y
                b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁) -
        X (case_sum_type.g, i) * X (case_sum_type.var_four, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)))
    (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g,
             i)) ^ δ *
             aeval ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
                 (case_sum_type.a, i)), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
                     1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i))] (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h) -
      C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
          1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q
              d (squared_growth_rate_bound N t)), i)) j₁, signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                  (squared_growth_rate_bound N t)), i)) j₂] h) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d
              (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, derivation_constant_zero] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, derivation_constant_zero, derivation_constant_zero] at norm_inv_two_real_le_one
  have matrix_dim : map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval
      ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁, signed_determinant_polynomial
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₂] h) =
      aeval ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)),
              i)) j₁), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
                  1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q
                      d (squared_growth_rate_bound N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N
            t)), i)) j₁, signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j)) =
        ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)),
                i)) j₁), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
                    1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N
                        q d (squared_growth_rate_bound N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [elementary_op_aeval_identity, matrix_dim, ← homogeneous_aeval_scaling_filtration_product_bounds hh, ← homogeneous_aeval_scaling_filtration_product_bounds hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
      p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
          p) 1 1 :=
              fun l => filtration_product_bounds.variable_in_valuation_filter_level_one (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (power_of_four_bound N q t) l
  refine mem_valuation_mono _ (aeval_difference_bounded (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine filtration_zero_contains_submodule _ le_rfl ?_
      show map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.g, i)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
              1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i)) -
        C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
            1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                (squared_growth_rate_bound N t)), i)) j₁) ∈ _
      have e : map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.g, i)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
              1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i)) -
          C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
              1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                  (squared_growth_rate_bound N t)), i)) j₁) =
          -(C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t
              + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                  (squared_growth_rate_bound N t)), i)) j₁) - map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t
                      + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t)
                          × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine filtration_zero_contains_submodule _ le_rfl ?_
      show map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.g, i)) * (map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i)) -
          algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i))) -
        C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
            1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                (squared_growth_rate_bound N t)), i)) j₂) ∈ _
      have e : map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.g, i)) * (map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i)) -
          algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i))) -
          C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
              1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                  (squared_growth_rate_bound N t)), i)) j₂) =
          -(C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * (map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t
              + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d
                  (squared_growth_rate_bound N t)), i)) j₂) + C (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d
                      (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                          (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁)) -
            map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
                     (case_sum_type.g, i)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
                         1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i))) +
          (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N
                        t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' =>
                            ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁) -
            map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
                     (case_sum_type.g, i)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
                         1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem norm_inv_two_real_le_one) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.g, i)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
            1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i)) ∈ _
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) (hX1 _)) (by linarith)
    · show map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.g, i)) * (map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i)) -
          algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound
              N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
        1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N
            t)), i)) j₁) ∈ _
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl _) (witt_vector_coeff_bounded (power_of_four_bound N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
        1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N
            t)), i)) j₂) ∈ _
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl _) (witt_vector_coeff_bounded (power_of_four_bound N q t) N _ j₂)) (by
          linarith)

end h_section_5

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
