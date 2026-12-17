import Proofs.valuation_ball_properties

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework filtration_product_bounds

theorem dimension_bound_chain {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * degree_bound_exponent_witt_vector_filtration_2 N q d t ≤ grand_bound_to_the_eight N q d t u ∧
    d * (cubic_expansion_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) ≤ grand_bound_to_the_eight N q d t u ∧
    d * (cubic_expansion_param N q d t + triple_product_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) + d * degree_bound_total N (squared_base_times_linear_param N q t) (triple_product_param N q d t) +
      d * composite_bound_function_witt_vector_filtration_2 N q d t ≤ half_degree_bound N q d t u ∧
    d * ((N + 1) * composite_bound_function_witt_vector_filtration_2 N q d t) + d * (cubic_expansion_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t) ≤ half_degree_bound N q d t u ∧
    composite_bound_function_witt_vector_filtration_2 N q d t ≤ grand_bound_to_the_eight N q d t u ∧ linear_in_derived_param N q t ≤ grand_bound_to_the_eight N q d t u ∧ 1 ≤ grand_bound_to_the_eight N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + squared_base_times_linear_param N q t + linear_in_derived_param N q t + quadratic_form_height_and_lattice_definitions N q d t + cubic_expansion_param N q d t + scaled_product_param
      N q d t + count_times_N_times_f N q t +
    triple_product_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t + energy_coefficient N q d t u + recursive_sequence_bound_witt_vector_filtration_2 N q d t u (d + 1) + step_increment_witt_vector_filtration_2 N q d t u (d + 1) +
    composite_bound_expression_witt_vector_filtration_2 N q d t + q_times_N N q t + 10 := ⟨_, rfl⟩
  have hk : grand_bound_to_the_eight N q d t u = S ^ 8 := by rw [hS]; rfl
  have degree_le_x : half_degree_bound N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h_s_ge_ten : 10 ≤ S := by omega
  have h_contradiction : N ≤ S := by omega
  have h_sum_in_span : d ≤ S := by omega
  have hTS : cubic_expansion_param N q d t ≤ S := by omega
  have h_last_hyp_2 : triple_product_param N q d t ≤ S := by omega
  have h_kappa_le_s : composite_bound_function_witt_vector_filtration_2 N q d t ≤ S := by omega
  have h_mem_filter_2 : squared_base_times_linear_param N q t ≤ S := by omega
  have hrS : linear_in_derived_param N q t ≤ S := by omega
  have hA1 : 1 ≤ quadratic_form_height_and_lattice_definitions N q d t := by unfold quadratic_form_height_and_lattice_definitions; omega
  have norm_inv_two_complex_le_one : cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) ≤ energy_coefficient N q d t u := by
    unfold energy_coefficient
    have h1 : cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) ≤
        2 * cubic_expansion_param N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + cubic_expansion_param N q d t +
          2 * composite_bound_function_witt_vector_filtration_2 N q d t * N := by
      have witness_exists_2 : scaled_product_param N q d t ≤ 2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t := by
        have : scaled_product_param N q d t ≤ quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) ≤
          cubic_expansion_param N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + cubic_expansion_param N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ witness_exists_2) _
      have cover_refinement : cubic_expansion_param N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) ≤
          2 * cubic_expansion_param N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : cubic_expansion_param N q d t * (scaled_product_param N q d t + 1) + triple_product_param N q d t + count_times_N_times_f N q t + q_times_N N q t + 4 ≤
      S := by omega
  have h_product_bound : degree_bound_exponent_witt_vector_filtration_2 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : degree_bound_total N (squared_base_times_linear_param N q t) (triple_product_param N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : degree_bound_base (squared_base_times_linear_param N q t) (triple_product_param N q d t) = composite_bound_function_witt_vector_filtration_2 N q d t := rfl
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
    calc d * degree_bound_exponent_witt_vector_filtration_2 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul h_sum_in_span h_product_bound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (cubic_expansion_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul h_sum_in_span (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [degree_le_x, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (cubic_expansion_param N q d t + triple_product_param N q d t + degree_bound_exponent_witt_vector_filtration_2 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul h_sum_in_span (by omega)
    have h2 : d * degree_bound_total N (squared_base_times_linear_param N q t) (triple_product_param N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul h_sum_in_span homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have h3 : d * composite_bound_function_witt_vector_filtration_2 N q d t ≤ S * S := Nat.mul_le_mul h_sum_in_span h_kappa_le_s
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [h_pow_inequality, ten_cubed_le_pow4, h_sq_le_cube, h_pow_bound_2, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [degree_le_x, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * composite_bound_function_witt_vector_filtration_2 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul h_sum_in_span (Nat.mul_le_mul (by omega) h_kappa_le_s)
    have h2 : d * (cubic_expansion_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t) ≤ S * (S + S) := Nat.mul_le_mul h_sum_in_span (by omega)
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

theorem derivation_constant_zero {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : map_stab p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem map_rename_commutes_witt_vector_filtration_2 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : index_type_injections N q d => (l, i)) (signed_minor_determinant (N := N) (q := q) (d := d) R j)) =
      signed_determinant_polynomial K (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j := by
  rw [signed_minor_determinant, signed_determinant_polynomial, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem ideal_membership_pair (commutator_in_r : frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2) (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ grand_bound_to_the_eight N q d t u) :
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (C (M₀ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁ -
             X (index_type_injections.g, i) * X (index_type_injections.a, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
               (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) ∧
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (C (M₀ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂ +
             C (pair_element : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) - X (index_type_injections.g, i) * X
                     (index_type_injections.var_four, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
               (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
  have key := fun x => commutator_in_r N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, map_rename_commutes_witt_vector_filtration_2]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, map_rename_commutes_witt_vector_filtration_2]

end h_section_2

section h_section_5
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem homogeneous_frobenius_bound (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁ - X (index_type_injections.g, i) * X (index_type_injections.a, i)) ∈ evaluation_submodule_bounded_height_framework p
                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)))
    (norm_inv_two_real_le_one : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂ + C (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * signed_determinant_polynomial
                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) -
        X (index_type_injections.g, i) * X (index_type_injections.var_four, i)) ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)))
    (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ δ *
             aeval ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)),
                 map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.var_four, i))]
                          (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h) -
      C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
                  signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] h) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, derivation_constant_zero] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, derivation_constant_zero, derivation_constant_zero] at norm_inv_two_real_le_one
  have matrix_dim : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
          signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] h) =
      aeval ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁),
              map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                       (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        ((![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
            signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] : Fin 2 →
                                          MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j)) =
        ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁),
                map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                         (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂)] := by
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
  have hX1 : ∀ l, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
      (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
          fun l => variable_in_valuation_filter_level_one (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (squared_base_times_linear_param N q t) l
  refine mem_valuation_mono _ (aeval_difference_bounded (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine filtration_zero_contains_submodule _ le_rfl ?_
      show map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) * map_stab p
          (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)) -
        C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) ∈ _
      have e : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.g, i)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X (index_type_injections.a, i)) -
          C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                  (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) =
          -(C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                  (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) - map_stab p
                  (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                      (X (index_type_injections.g, i)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine filtration_zero_contains_submodule _ le_rfl ?_
      show map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.g, i)) * (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X (index_type_injections.var_four, i)) -
          algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p
              (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i))) -
        C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂) ∈ _
      have e : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.g, i)) * (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X (index_type_injections.var_four, i)) -
          algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p
              (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i))) -
          C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                  (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂) =
          -(C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                  (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂) + C
                  (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                                    (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁)) -
            map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                     (X (index_type_injections.g, i)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                         (X (index_type_injections.var_four, i))) +
          (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) • (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p
                        (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                            (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) -
            map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                     (X (index_type_injections.g, i)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                         (X (index_type_injections.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem norm_inv_two_real_le_one) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) * map_stab p
          (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)) ∈ _
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) (hX1 _)) (by linarith)
    · show map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.g, i)) * (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (X (index_type_injections.var_four, i)) -
          algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p
              (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) ∈ _
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl _) (witt_vector_coeff_bounded (squared_base_times_linear_param N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂) ∈ _
      exact ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl _) (witt_vector_coeff_bounded (squared_base_times_linear_param N q t) N _ j₂))
          (by linarith)

end h_section_5

theorem membership_monotone_decreasing_x {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : y ≤ x) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)

theorem det_coeff_zero_nonzero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (inverse_matrix_witt_map p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [inverse_matrix_witt_map, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem aeval_commutes_with_truncation {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    map_stab p dep K (aeval f h) = aeval (fun j => map_stab p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem degree_bound_for_witt_vector_product {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_b_le_c_n : frobenius_constant_coeff_ideal_membership_witt_vector_filtration_2)
    (from_membership : 1 ≤ grand_bound_to_the_eight N q d t u) (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ composite_bound_function_witt_vector_filtration_2 N q d t) {δ₁ : ℝ}
    (v_le_bound_expr : ∏ i, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
                    signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] (h i)) ∈
      (define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 δ₁) :
    witt_product_of_frobenius_powers p N q d t * witt_product_of_aeval p N q d t (fun i => shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) ∈
      (define_null_submodule p N q d σ (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u) (define_auxiliary_polynomial_witt_vector_filtration_2 N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
          (node_weight_assignment N q d t c h') (weighted_sum_sequence N q d t u h') (secondary_sequence_with_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p
          (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (max (δ₁ + d * composite_bound_function_witt_vector_filtration_2 N q d t) (0 + d * ((N + 1) * composite_bound_function_witt_vector_filtration_2 N q d t) +
            d * (cubic_expansion_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t))) := by
  classical
  have h_lift_preserves_pair := fun i => ideal_membership_pair h_b_le_c_n σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i from_membership
  have hX1 : ∀ l, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p
      (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
          fun l => variable_in_valuation_filter_level_one (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (squared_base_times_linear_param N q t) l
  have h_nonneg_expression : (0 : ℝ) ≤ composite_bound_function_witt_vector_filtration_2 N q d t := Nat.cast_nonneg _
  have valuation_subring_integral_2 : (0 : ℝ) ≤ cubic_expansion_param N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have height_discriminant : ∀ i, (δ i : ℝ) ≤ composite_bound_function_witt_vector_filtration_2 N q d t := fun i => by exact_mod_cast hle i
  have mv_polynomial_split_var_equiv : witt_product_of_frobenius_powers p N q d t = ∏ i, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ composite_bound_function_witt_vector_filtration_2 N q d t := by
    simp only [witt_product_of_frobenius_powers, map_prod, map_mul, map_pow]
  have nonvanishing_product_lambda_action_and_filtration : witt_product_of_aeval p N q d t (fun i => shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) =
      ∏ i, aeval (fun j => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          ((![X (index_type_injections.a, i), X (index_type_injections.var_four, i)] : Fin 2 → MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j))
        (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) := by
    simp only [witt_product_of_aeval, map_prod, aeval_commutes_with_truncation]
  have eA : ∀ i, (fun j => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      ((![X (index_type_injections.a, i), X (index_type_injections.var_four, i)] : Fin 2 → MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j)) =
      ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)),
          map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.var_four, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at nonvanishing_product_lambda_action_and_filtration
  rw [mv_polynomial_split_var_equiv, nonvanishing_product_lambda_action_and_filtration, ← Finset.prod_mul_distrib]
  have eT : ∀ i, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ composite_bound_function_witt_vector_filtration_2 N q d t *
      aeval ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)),
          map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.var_four, i))]
                   (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) =
      (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ (composite_bound_function_witt_vector_filtration_2 N q d t - δ i)) *
      (map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ δ i *
        aeval ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)),
            map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.var_four, i))]
                     (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i))) := by
    intro i
    have e : map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.g, i)) ^ composite_bound_function_witt_vector_filtration_2 N q d t =
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                 (X (index_type_injections.g, i)) ^ (composite_bound_function_witt_vector_filtration_2 N q d t - δ i) * map_stab p
                 (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
      fun i => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.g, i)) ^ δ i *
    aeval ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)),
        map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.var_four, i))]
                 (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) with hα
  set β : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
      fun i => C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i *
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
                 signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] (h i)) with hβ
  set valuation_subring_matrix_transfer : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
      fun i => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t *
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (X (index_type_injections.g, i)) ^ (composite_bound_function_witt_vector_filtration_2 N q d t - δ i) with hP1
  have h_alpha_snd : ∀ i, α i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      (((N : ℝ) + 1) * composite_bound_function_witt_vector_filtration_2 N q d t) := by
    intro i
    have h1 := aeval_in_valued_set (p := p) (ω := 1)
        ![map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.a, i)),
            map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.var_four, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i))
      (elementary_op_preserves_homogeneity _ (hhom i)).totalDegree_le
    refine ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (poly_x_pow_mem_valuation (squared_base_times_linear_param N q t) _ (δ i)) h1) ?_
    nlinarith [height_discriminant i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_le_min : ∀ i, β i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      (((N : ℝ) + 1) * composite_bound_function_witt_vector_filtration_2 N q d t) := by
    intro i
    have h1 := aeval_in_valued_set (p := p) (ω := 1)
        (fun j => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            ((![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
                signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁) ∈ _
          exact witt_vector_coeff_bounded (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (squared_base_times_linear_param N q t) N _ j₁
        · show map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
              (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂) ∈ _
          exact witt_vector_coeff_bounded (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (squared_base_times_linear_param N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← aeval_commutes_with_truncation] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ composite_bound_function_witt_vector_filtration_2 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (height_discriminant i) hN1 (Nat.cast_nonneg _) h_nonneg_expression
    nlinarith
  have hdiff := finset_prod_diff_mem_valuation (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
      (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (composite_bound_function_witt_vector_filtration_2 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_nonneg_expression)
    (fun i _ => mem_valuation_mono _ (homogeneous_frobenius_bound hN σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (h_lift_preserves_pair i).1 (h_lift_preserves_pair i).2
        (h i) (hhom i))
      (by nlinarith [height_discriminant i]))
    (fun i _ => h_alpha_snd i) (fun i _ => h_le_min i)
  have product_in_graded_ideal : ∏ i, valuation_subring_matrix_transfer i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
      (∑ _i : Fin d, ((cubic_expansion_param N q d t : ℝ) + composite_bound_function_witt_vector_filtration_2 N q d t)) :=
    product_in_valued_set _ _ _ fun i _ => ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (poly_x_pow_mem_valuation (squared_base_times_linear_param N q t) _ _)
      (poly_x_pow_mem_valuation (squared_base_times_linear_param N q t) _ _)) (by
        have : ((composite_bound_function_witt_vector_filtration_2 N q d t - δ i : ℕ) : ℝ) ≤ composite_bound_function_witt_vector_filtration_2 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have C_times_plus_T_pow : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [C_times_plus_T_pow] at product_in_graded_ideal
  rw [C_times_plus_T_pow] at hdiff
  have e2 : (∏ i, valuation_subring_matrix_transfer i) * ∏ i, α i = (∏ i, valuation_subring_matrix_transfer i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.g, i)) ^ (composite_bound_function_witt_vector_filtration_2 N q d t - δ i))) *
        ∏ i, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t *
          map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                   (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
                       signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂] (h i)) := by
    have : (∏ i, valuation_subring_matrix_transfer i) * ∏ i, β i = (∏ i, (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i * map_stab p
        (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (X (index_type_injections.g, i)) ^ (composite_bound_function_witt_vector_filtration_2 N q d t - δ i))) *
        ∏ i, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (X (index_type_injections.constant_1, i)) ^ cubic_expansion_param N q d t * map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
                (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                    (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₁,
                        signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((index_type_injections.y b j' : index_type_injections N q d), i)) j₂]
                                                      (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_right (ball_monotone_inclusion (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_valuation_mul_add _ product_in_graded_ideal hdiff)
  · have hQ : ∏ i, (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i * map_stab p
        (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (X (index_type_injections.g, i)) ^ (composite_bound_function_witt_vector_filtration_2 N q d t - δ i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
                                                              (∑ _i : Fin d, (composite_bound_function_witt_vector_filtration_2 N q d t : ℝ)) :=
      product_in_valued_set _ _ _ fun i _ => ball_monotone_membership
          (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (δ i))
        (poly_x_pow_mem_valuation (squared_base_times_linear_param N q t) _ _)) (by
          have : ((composite_bound_function_witt_vector_filtration_2 N q d t - δ i : ℕ) : ℝ) ≤ composite_bound_function_witt_vector_filtration_2 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [C_times_plus_T_pow] at hQ
    exact mem_valuation_mono _ (mul_mem_valuation_mul_add _ hQ v_le_bound_expr) (le_max_left _ _)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
