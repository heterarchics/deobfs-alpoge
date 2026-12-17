import Proofs.frobenius_twist_poly_bound

section
noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework filtration_product_bounds

private theorem membership_monotone_decreasing_x {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω
    : ι → ℝ}
    {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : y ≤ x) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_superlevel_iff.2 fun a ha => h.trans (mem_closed_superlevel_iff.1 hQ a ha)

private theorem membership_monotone_decreasing_x_fixed_degree {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ support_restriction_submodule p K m N x) (h : y ≤
        x) : Q ∈ support_restriction_submodule p K m N y := by
  rw [support_restriction_submodule, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem witt_vector_det_coeff_zero_nonzero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i
        : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (mapped_matrix_inverse p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [mapped_matrix_inverse, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem aeval_commutes_with_truncation {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    map_stab p dep K (aeval f h) = aeval (fun j => map_stab p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem degree_bound_for_witt_vector_product {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN :
    2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (h_lift_growth_bound
        : Fin d → Fin q)
    (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (h_b_le_c_n : frobenius_constant_coeff_ideal_membership_polynomial_system_degree_bounds)
    (from_membership : 1 ≤ grand_bound_to_the_eighth N q d t u) (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ bound_expression_b N q d t) {δ₁ : ℝ}
    (v_le_bound_expr : ∏ i, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q
            t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' :
                case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁, signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' :
                    case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₂] (h i)) ∈
      (null_stein_submodule p N q d (squared_growth_rate_bound N t) σ (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u) (multivariable_poly_construction N q d t R B h_lift_growth_bound M M₀ pair_element
          j₁ j₂)
          (case_wise_real_value N q d t c h') (recursive_real_sequence_polynomial_system_degree_bounds N q d t u h') (recursive_sequence_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
              p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d
              (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 δ₁) :
    product_monomial_polynomial p N q d t * product_aeval_polynomial p N q d t (fun i => shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) ∈
      (null_stein_submodule p N q d (squared_growth_rate_bound N t) σ (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u) (multivariable_poly_construction N q d t R B h_lift_growth_bound M M₀ pair_element
          j₁ j₂)
          (case_wise_real_value N q d t c h') (recursive_real_sequence_polynomial_system_degree_bounds N q d t u h') (recursive_sequence_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
              p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d
              (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (max (δ₁ + d * bound_expression_b N q d t) (0 + d * ((N + 1) * bound_expression_b N q d t) + d * (bound_expression_a N q d t +
            bound_expression_b N q d t))) := by
  classical
  have h_lift_preserves_pair := fun i => ideal_membership_pair h_b_le_c_n σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i from_membership
  have hX1 : ∀ l, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
      p) (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
          p) 1 1 :=
              fun l => filtration_product_bounds.variable_in_valuation_filter_level_one (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (power_of_four_bound N q t) l
  have h_nonneg_expression : (0 : ℝ) ≤ bound_expression_b N q d t := Nat.cast_nonneg _
  have valuation_subring_integral_2 : (0 : ℝ) ≤ bound_expression_a N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have height_discriminant : ∀ i, (δ i : ℝ) ≤ bound_expression_b N q d t := fun i => by exact_mod_cast hle i
  have mv_polynomial_split_var_equiv : product_monomial_polynomial p N q d t = ∏ i, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
      1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
          Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ bound_expression_b N q d t := by
    simp only [product_monomial_polynomial, map_prod, map_mul, map_pow]
  have nonvanishing_product_lambda_action_and_filtration : product_aeval_polynomial p N q d t (fun i => shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) =
      ∏ i, aeval (fun j => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((![X (case_sum_type.a, i), X (case_sum_type.var_four, i)] : Fin 2 → MvPolynomial _
              (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j))
        (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) := by
    simp only [product_aeval_polynomial, map_prod, aeval_commutes_with_truncation]
  have eA : ∀ i, (fun j => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((![X (case_sum_type.a, i), X (case_sum_type.var_four, i)] : Fin 2 → MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
          p)) j)) =
      ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.a, i)), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
              1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at nonvanishing_product_lambda_action_and_filtration
  rw [mv_polynomial_split_var_equiv, nonvanishing_product_lambda_action_and_filtration, ← Finset.prod_mul_distrib]
  have eT : ∀ i, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
      p) (X (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q
          t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ bound_expression_b N q d t *
      aeval ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.a, i)), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
              1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i))] (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) =
      (map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t
              + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ (bound_expression_b N q d t - δ i)) *
      (map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g,
          i)) ^ δ i *
        aeval ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
            (case_sum_type.a, i)), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
                1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i))] (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h
                    i))) := by
    intro i
    have e : map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.g, i)) ^ bound_expression_b N q d t =
        map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
                 (case_sum_type.g, i)) ^ (bound_expression_b N q d t - δ i) * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d =>
                     power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1 := fun
      i => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.g, i)) ^ δ i *
    aeval ![map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.a, i)), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
            p) (X (case_sum_type.var_four, i))] (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i)) with hα
  set β : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1 := fun
      i => C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i *
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial
             (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)),
                 i)) j₁, signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)),
                     i)) j₂] (h i)) with hβ
  set valuation_subring_matrix_transfer : Fin d → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1 :=
      fun i => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
          (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t *
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g,
             i)) ^ (bound_expression_b N q d t - δ i) with hP1
  have h_alpha_snd : ∀ i, α i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
      1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((N : ℝ) + 1) * bound_expression_b N q d t) := by
    intro i
    have h1 := filtration_product_bounds.aeval_in_valued_set (p := p) (ω := 1) ![map_stab p
        (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d =>
        power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.a, i)), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
                            Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.var_four, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h
          i))
      (elementary_op_preserves_homogeneity _ (hhom i)).totalDegree_le
    refine ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (poly_x_pow_mem_valuation (power_of_four_bound N q t) _ (δ i)) h1) ?_
    nlinarith [height_discriminant i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have h_le_min : ∀ i, β i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
      1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (((N : ℝ) + 1) * bound_expression_b N q d t) := by
    intro i
    have h1 := filtration_product_bounds.aeval_in_valued_set (p := p) (ω := 1)
        (fun j => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) ×
        Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b
            j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁, signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' :
                case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
            p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i))
                j₁) ∈ _
          exact witt_vector_coeff_bounded (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (power_of_four_bound N q t) N _ j₁
        · show map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
            p) (signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i))
                j₂) ∈ _
          exact witt_vector_coeff_bounded (p := p) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (power_of_four_bound N q t) N _ j₂) (h i) (hhom
              i).totalDegree_le
    rw [← aeval_commutes_with_truncation] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ bound_expression_b N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (height_discriminant i) hN1 (Nat.cast_nonneg _) h_nonneg_expression
    nlinarith
  have hdiff := finset_prod_diff_mem_valuation (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
      (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) +
          1) * (bound_expression_b N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) h_nonneg_expression)
    (fun i _ => mem_valuation_mono _ (homogeneous_frobenius_bound hN σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i (h_lift_preserves_pair i).1 (h_lift_preserves_pair i).2
        (h i) (hhom i))
      (by nlinarith [height_discriminant i]))
    (fun i _ => h_alpha_snd i) (fun i _ => h_le_min i)
  have product_in_graded_ideal : ∏ i, valuation_subring_matrix_transfer i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t +
      1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (∑ _i : Fin d, ((bound_expression_a N q d t : ℝ) + bound_expression_b N q d t)) :=
    filtration_product_bounds.product_in_valued_set _ _ _
        fun i _ => ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (poly_x_pow_mem_valuation (power_of_four_bound N q t) _ _)
      (poly_x_pow_mem_valuation (power_of_four_bound N q t) _ _)) (by
        have : ((bound_expression_b N q d t - δ i : ℕ) : ℝ) ≤ bound_expression_b N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have C_times_plus_T_pow : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [C_times_plus_T_pow] at product_in_graded_ideal
  rw [C_times_plus_T_pow] at hdiff
  have e2 : (∏ i, valuation_subring_matrix_transfer i) * ∏ i, α i = (∏ i, valuation_subring_matrix_transfer i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound
          N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ (bound_expression_b N q d t - δ i))) *
        ∏ i, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
            (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t *
          map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval
                   ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁,
                       signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)),
                                                     i)) j₂] (h i)) := by
    have : (∏ i, valuation_subring_matrix_transfer i) * ∏ i, β i = (∏ i, (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i * map_stab p (fun _ : case_sum_type N
        q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ (bound_expression_b N q d t
            - δ i))) *
        ∏ i, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
            (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q
                t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' :
                    case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁, signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b
                        j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_right (ball_monotone_inclusion (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_valuation_mul_add _ product_in_graded_ideal hdiff)
  · have hQ : ∏ i, (C (M₀ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ δ i * map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d
      => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.g, i)) ^ (bound_expression_b N q d t - δ i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (∑ _i :
                                                              Fin d, (bound_expression_b N q d t : ℝ)) :=
      filtration_product_bounds.product_in_valued_set _ _ _
          fun i _ => ball_monotone_membership (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (constant_in_valuation_filter le_rfl (M₀ :
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (δ i))
        (poly_x_pow_mem_valuation (power_of_four_bound N q t) _ _)) (by
          have : ((bound_expression_b N q d t - δ i : ℕ) : ℝ) ≤ bound_expression_b N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [C_times_plus_T_pow] at hQ
    exact mem_valuation_mono _ (mul_mem_valuation_mul_add _ hQ v_le_bound_expr) (le_max_left _ _)

theorem main_theorem_implication_chain : main_theorem_implication_chain_polynomial_system_degree_bounds := by
  intro h_intro_17 h_filtration_bound h_finite_dim h_coord_height_2 h_b_le_c_n h_size_param hDiv
  intro N q d t u hN hd p _ hp R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ j_eq_j_prime hj hM h_continuous_bound det_bound_divisibility c h' hc hh'
  classical
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, h_nonneg_n_kappa, galois_topology_filter, h_membership⟩ := dimension_bound_chain (N := N) (q := q) (d := d) (t := t) (u
      := u) hN hd
  have valuation_subring_integral_2 : (0 : ℝ) ≤ bound_expression_a N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ power_of_four_bound N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ squared_growth_rate_bound N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ squared_growth_rate_bound N t := Nat.one_le_iff_ne_zero.2 (by unfold squared_growth_rate_bound growth_rate_bound_height_and_lattice_definitions; positivity)
  have cubic_expression_bound : (4 * power_of_four_bound N q t + 4) * (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1) ≤ bound_expression_a N q d t := by
      unfold bound_expression_a; omega
  have hTm : ((4 * power_of_four_bound N q t + 4) * (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1) : ℝ) ≤ bound_expression_a N q d t := by
      exact_mod_cast cubic_expression_bound
  have cumulative_implication : (4 * power_of_four_bound N q t + 4 : ℝ) ≤ bound_expression_a N q d t := by
    have h1 : 4 * power_of_four_bound N q t + 4 ≤ (4 * power_of_four_bound N q t + 4) * ((power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans cubic_expression_bound
  have h_applied_4 : (power_of_four_bound N q t + 1) * (power_of_four_bound N q t + 2) ≤ bound_expression_a N q d t := by
    have h1 : power_of_four_bound N q t + 2 ≤ (4 * power_of_four_bound N q t + 4) * (squared_growth_rate_bound N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (power_of_four_bound N q t), Nat.zero_le (power_of_four_bound N q t * squared_growth_rate_bound N t)]
    have h2 : (power_of_four_bound N q t + 1) * (power_of_four_bound N q t + 2) ≤ (4 * power_of_four_bound N q t + 4) * (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N
        t + 1) :=
      calc _ ≤ (power_of_four_bound N q t + 1) * ((4 * power_of_four_bound N q t + 4) * (squared_growth_rate_bound N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans cubic_expression_bound
  have hb : 8 * (q + 1) * N ≤ 2 ^ log_bound_height_and_lattice_definitions N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((log_bound_height_and_lattice_definitions N q + 1) * N) ≤ 2 ^ linear_bound_height_and_lattice_definitions N q := by
    have e : 2 ^ linear_bound_height_and_lattice_definitions N q = 2 ^ log_bound_height_and_lattice_definitions N q * 2 ^ N * 2 ^ ((log_bound_height_and_lattice_definitions N q + 1) * N) := by
      rw [linear_bound_height_and_lattice_definitions, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ h_eval_ne_zero_8 unit_scaling_witness h_choose_prop h_choose_result_2 h_choose_8 using fun i : Fin d =>
    h_intro_17 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N q (squared_growth_rate_bound N t) (log_bound_height_and_lattice_definitions N q) (linear_bound_height_and_lattice_definitions N q) (scaled_offset N q t) (power_of_four_bound N q t) (bound_expression_a N q d
        t)
      (mapped_matrix_inverse p N q d σ B i) (by omega) (lt_of_le_of_lt galois_topology_filter hp) hb hc' rfl h_applied_4
  have hds : ∀ i, γ i ≤ scaled_cubic N q d t := by
    intro i
    have e : ((scaled_cubic N q d t : ℕ) : ℝ) = N * (scaled_offset N q t + 3 + (log_bound_height_and_lattice_definitions N q + 1 + 2 * linear_bound_height_and_lattice_definitions N
        q)) * bound_expression_a N q d t := by
      simp only [scaled_cubic, offset_bound_height_and_lattice_definitions]; push_cast; ring
    have := h_choose_prop i
    rw [e]; linarith
  have h_pairing_le_theta : ∀ I : grid_index_type fun _ : Fin N => power_of_four_bound N q t + 1, 0 ≤ field_extension_degree p 1 I :=
    fun I => finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : grid_index_type fun _ : Fin N => power_of_four_bound N q t + 1), field_extension_degree p 1 I ≤ 4 * (power_of_four_bound N q t : ℝ) +
      3 → ∀ j,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1) (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t)
          N (mapped_matrix_inverse p N q d σ B i f))
          (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
              p) (indicator_function_graded_ideal_witt_constructions {j}) (scaled_offset N q t * bound_expression_a N q d t) := by
    intro i f I hI j
    exact membership_monotone_decreasing_x (h_finite_dim p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N _ _ (P0 i) _ _ (witt_vector_det_coeff_zero_nonzero σ B i f (det_bound_divisibility i f))
        (h_choose_result_2 i f) I hI j) (by linarith)
  have eventually_near_zero : ∀ i f (I : grid_index_type fun _ : Fin N => power_of_four_bound N q t + 1), field_extension_degree p 1 I ≤ 4 * (power_of_four_bound N q t : ℝ) + 3
      →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ squared_growth_rate_bound N t) →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (monomial_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N e)
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i
              f)) (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i))) ∈
        support_restriction_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N ((scaled_offset N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - offset_bound_height_and_lattice_definitions N q) *
            bound_expression_a N q d t +
          (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1)) := by
    intro i f I hI e he hle
    have hI' : field_extension_degree p 1 I ≤ ((4 * power_of_four_bound N q t + 3 : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := h_filtration_bound p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (squared_growth_rate_bound N t) (power_of_four_bound N q t) (4 * power_of_four_bound N q t + 3) (mapped_matrix_inverse p N q
        d σ
        B i f) e (P0 i) _
      (witt_vector_det_coeff_zero_nonzero σ B i f (det_bound_divisibility i f)) hle (h_choose_8 i f e he hle) I hI'
    refine membership_monotone_decreasing_x_fixed_degree h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have h_unit_valuation : (offset_bound_height_and_lattice_definitions N q : ℝ) = log_bound_height_and_lattice_definitions N q + 2 * linear_bound_height_and_lattice_definitions N q + 4 := by simp [offset_bound_height_and_lattice_definitions]
    rw [show ((4 * power_of_four_bound N q t + 3 : ℕ) : ℝ) = 4 * (power_of_four_bound N q t : ℝ) + 3 by push_cast; ring, h_unit_valuation]
    nlinarith [mul_le_mul_of_nonneg_right hE valuation_subring_integral_2, hTm]
  have h_indicator_eval : ∀ i (I : grid_index_type fun _ : Fin N => power_of_four_bound N q t + 1) (a : Fin (N - 1) → WittVector p
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      field_extension_degree p 1 I ≤ 4 * (power_of_four_bound N q t : ℝ) + 3 →
      (∃ R' : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1, R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2
          p _ _ 1 (degree_bound_exponent_height_and_lattice_definitions N q d t) ∧
        R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun x => case_wise_real_value N q d t c h' x.1) (recursive_real_sequence_polynomial_system_degree_bounds N q d t u h' 0 / d) ∧
        scaled_evaluation_product_polynomial_system_degree_bounds p N q d t (power_of_four_bound N q t + 1) i a (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0
                                                                  i)) - R' ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_height_and_lattice_definitions N q d t)) ∧
      scaled_evaluation_product_polynomial_system_degree_bounds p N q d t (power_of_four_bound N q t + 1) i a (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) ∈
        (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.constant_2, i)) ^ bound_expression_a N q d
            t} ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (degree_bound_exponent_height_and_lattice_definitions N q d t) ∧
      scaled_evaluation_product_polynomial_system_degree_bounds p N q d t (power_of_four_bound N q t + 1) i a (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I (P0 i)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (bound_expression_a N q
                                                              d t + (scaled_cubic N q d t : ℝ)) := by
    intro i I a hI
    have q_exists := derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I (unit_scaling_witness i)
    have hγ' : γ i - field_extension_degree p 1 I ≤ scaled_cubic N q d t := by linarith [hds i, h_pairing_le_theta I]
    exact ⟨h_size_param N q d t u hN hd p hp R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ det_bound_divisibility c h' hc hh' i a _ _ q_exists hγ'
        (fun f j => hframe i f I hI j),
      hDiv h_filtration_bound N q d t u hN hd p hp R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ hM det_bound_divisibility i a _ _ q_exists hγ'
        (fun f e he hle => eventually_near_zero i f I hI e he hle),
      ball_monotone_membership (witt_vector_shifted_ev_filtration_bound i a q_exists) (by linarith [h_pairing_le_theta I])⟩
  choose R' hR1 valuation_compat valuation_compat_expansion using fun i I a hI => (h_indicator_eval i I a hI).1
  have h_one_le_k : (d : ℝ) * degree_bound_exponent_height_and_lattice_definitions N q d t ≤ grand_bound_to_the_eighth N q d t u := by exact_mod_cast n1
  have pow_bound_q : (d : ℝ) * (bound_expression_a N q d t + degree_bound_exponent_height_and_lattice_definitions N q d t) ≤ grand_bound_to_the_eighth N q d t u := by exact_mod_cast shift_two
  have reduce_polynomial_identity_to_S : ∀ ch : Fin d → (grid_index_type (fun _ : Fin N => power_of_four_bound N q t + 1) × (Fin (N - 1) → WittVector p
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))),
      (∀ i, field_extension_degree p 1 (ch i).1 ≤ 4 * (power_of_four_bound N q t : ℝ) + 3) →
      ∏ i, scaled_evaluation_product_polynomial_system_degree_bounds p N q d t (power_of_four_bound N q t + 1) i (ch i).2 (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ch i).1 (P0 i)) ∈
        (null_stein_submodule p N q d (squared_growth_rate_bound N t) σ (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u) (multivariable_poly_construction N q d t R B h_lift_growth_bound M M₀ pair_element
            j₁ j₂)
          (case_wise_real_value N q d t c h') (recursive_real_sequence_polynomial_system_degree_bounds N q d t u h') (recursive_sequence_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
              p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : case_sum_type N q d
              (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (d * (bound_expression_a N q d t + (scaled_cubic N
                  q d t : ℝ) + degree_bound_exponent_height_and_lattice_definitions N q d t)) := by
    intro ch hch
    exact witt_vector_product_filtration_bound hd σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ c h' (Nat.cast_nonneg _) h_one_le_k pow_bound_q _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => valuation_compat _ _ _ _)
      (fun i => valuation_compat_expansion _ _ _ _) (fun i => (h_indicator_eval i _ _ (hch i)).2.1) (fun i => (h_indicator_eval i _ _ (hch
          i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((case_sum_type.y x.1 x.2 : case_sum_type N q d (squared_growth_rate_bound N
          t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [case_sum_type.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, v_le_bound_expr⟩ := filtration_product_selection_bound (p := p) (dep := (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d =>
      power_of_four_bound N q t + 1)) (K := (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (null_stein_submodule p N q d (squared_growth_rate_bound N t) σ (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N
                          q d t u) (multivariable_poly_construction N q d t R B h_lift_growth_bound M M₀ pair_element j₁ j₂)
                          (case_wise_real_value N q d t c h') (recursive_real_sequence_polynomial_system_degree_bounds N q d t u h') (recursive_sequence_step N q d t u) 1 ⊔ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
                              p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
                          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)))
    (fun ch : grid_index_type (fun _ : Fin N => power_of_four_bound N q t + 1) × (Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        =>
      field_extension_degree p 1 ch.1 ≤ 4 * (power_of_four_bound N q t : ℝ) + 3)
    (fun i => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.constant_1, i)) ^ bound_expression_a N q d t)
    (fun i ch => ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1) (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q
        t + 1) i ch.2)
      (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ bound_expression_b N q d t})
    (fun i h => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (aeval ![signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₁,
            signed_determinant_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun b j' => ((case_sum_type.y b j' : case_sum_type N q d (squared_growth_rate_bound N t)), i)) j₂] h))
    (δ₀ := d * (bound_expression_a N q d t + (scaled_cubic N q d t : ℝ) + degree_bound_exponent_height_and_lattice_definitions N q d t)) (b := degree_bound_total N (power_of_four_bound N q t)
        (scaled_cubic N q d t))
    (fun ch hch => reduce_polynomial_identity_to_S ch hch) ⟨(0, 0), by
      simp only [field_extension_degree, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index, map_zero]
      positivity⟩
    (fun i topologically_generates hNN => by
      obtain ⟨hb, h_main_bound, b_ne_zero_x, b_is_homogeneous, h_deform_prop, main_result_assembled_ultrametric_germ_davenport⟩ := h_coord_height_2 p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type N q d (squared_growth_rate_bound N t) ×
          Fin d) N (power_of_four_bound N q t)
        (scaled_cubic N q d t) (fun b j => ((case_sum_type.y b j : case_sum_type N q d (squared_growth_rate_bound N t)), i)) hN (hinj i)
        (lt_of_le_of_lt h_nonneg_n_kappa hp) (P0 i) (γ i) (h_eval_ne_zero_8 i) (unit_scaling_witness i) (hds i) topologically_generates
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨b_ne_zero_x, h_main_bound, b_is_homogeneous, h_deform_prop⟩, main_result_assembled_ultrametric_germ_davenport⟩)
  choose δ h_delta_witness h_delta_bound_4 using fun i => (hG i).2
  refine ⟨fun i => shear_substitution_valuation_filter_submodule_properties (pair_element : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (h i), δ,
    fun i => ⟨elementary_op_nonzero _ (hG i).1, elementary_op_preserves_homogeneity _ (h_delta_witness i), h_delta_bound_4 i⟩, ?_⟩
  have key := degree_bound_for_witt_vector_product hN σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ c h' h_b_le_c_n h_membership h δ h_delta_witness h_delta_bound_4 v_le_bound_expr
  refine mem_valuation_mono _ key ?_
  have hn3 : ((d * (bound_expression_a N q d t + scaled_cubic N q d t + degree_bound_exponent_height_and_lattice_definitions N q d t) + d * degree_bound_total N (power_of_four_bound N q t)
      (scaled_cubic N
      q d t) +
      d * bound_expression_b N q d t : ℕ) : ℝ) ≤ half_of_bound N q d t u := by exact_mod_cast degree_triple
  have h_n_ge_four : ((d * ((N + 1) * bound_expression_b N q d t) + d * (bound_expression_a N q d t + bound_expression_b N q d t) : ℕ) :
      ℝ) ≤ half_of_bound N q d t u := by
    exact_mod_cast square_cubic_bound
  push_cast at hn3 h_n_ge_four
  exact max_le (by linarith) (by linarith)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
