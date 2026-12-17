import Proofs.theta_function_lattice_2
import Proofs.empty_module

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ}

private theorem eval_scalar_mul_homogeneous_matrix_quadratic_forms (hG : G.IsHomogeneous k) (c : ℂ) (x : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem bilinear_form_matrix_identity_matrix_quadratic_forms (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    bilinear_form_evaluation_matrix_quadratic_forms b * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) a = ex (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a) * theta_series_with_shift_gaussian_theta_transformations_3 N Ω (affine_transform Ω a) b := by
  have e := congrFun (theta_inr_evaluation (P := (Ω, affine_transform Ω a)) h b) (.inl (.inl true))
  simp only [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms,
    basis_expansion_function, one_mul] at e
  rw [e, symmetric_form_expansion h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (bilinear_form_evaluation_matrix_quadratic_forms b)]

private noncomputable def weighted_eval_definition (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a)) * f ((N : ℂ) • affine_transform Ω a)

private theorem weighted_eval_equals_polynomial_eval (h : symmetric_positive_definite_imaginary Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    weighted_eval_definition N k Ω (fun z => eval (theta_function_gaussian_theta_transformations_3 N Ω z) G) a =
      eval (fun b => bilinear_form_evaluation_matrix_quadratic_forms b * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) ((N : ℝ) • a)) G := by
  simp only [bilinear_form_matrix_identity_matrix_quadratic_forms h]
  rw [eval_scalar_mul_homogeneous_matrix_quadratic_forms hG, weighted_eval_definition, ex, ex, ← Complex.exp_nat_mul]
  simp only [omega_form_smul, Prod.smul_fst, real_to_complex_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem weighted_eval_satisfies_condition (h : symmetric_positive_definite_imaginary Ω) (G : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ) :
    structure_differentiable_at_zero Ω (k * N ^ 2 : ℕ) (weighted_eval_definition N k Ω fun z => eval (theta_function_gaussian_theta_transformations_3 N Ω z) G) := by
  refine ⟨fun z => eval (theta_function_gaussian_theta_transformations_3 N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((differentiability_of_complex_matrix_function h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem weighted_eval_symmetry_sign (h : symmetric_positive_definite_imaginary Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    sqrt_eight_lambda_eta (k * N ^ 2 : ℕ) (lattice_span l) (weighted_eval_definition N k Ω fun z => eval (theta_function_gaussian_theta_transformations_3 N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        weighted_eval_definition N k Ω fun z => eval (theta_function_gaussian_theta_transformations_3 N Ω z) G := by
  funext a
  have shift (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : bilinear_form_evaluation_matrix_quadratic_forms b * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) ((N : ℝ) • (a + lattice_span l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (lattice_span l) a : ℝ)) *
        (bilinear_form_evaluation_matrix_quadratic_forms b * sqrt_eight_lambda_eta 1 (scaled_y0 b) (relation_data_fast_growing_bounds_algebraic Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := approximation_hypotheses_valuation_definitions.m_smul_in_image b
    have e := theta_quasi_periodicity_complex_exponential_fundamentals h (scaled_y0 b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_natCast, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry (scaled_y0 b), ← approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry (scaled_y0 b), hu, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula,
      ← approximation_hypotheses_valuation_definitions.exp_int_one] at e
    rw [smul_add, e, ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← approximation_hypotheses_valuation_definitions.ex_additive_law, mul_left_comm]
    congr 1
    refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry,
      approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry]
    push_cast
    ring
  rw [sqrt_eight_lambda_eta, Pi.smul_apply, weighted_eval_equals_polynomial_eval h hG, weighted_eval_equals_polynomial_eval h hG, funext shift, eval_scalar_mul_homogeneous_matrix_quadratic_forms hG, ← mul_assoc,
    ← approximation_hypotheses_valuation_definitions.exp_int_one, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem homogeneous_polynomial_span_dimension_bound : homogeneous_poly_span_dim_bound_gaussian_theta_transformations_3 := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (theta_function_gaussian_theta_transformations_3 N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := symmetric_positive_definite_imaginary.prime_ideal_dim_bound h (k := k * N ^ 2) (by positivity) (F := fun f : s => weighted_eval_definition N k τ f.1.1)
    (fun f => by rw [e]; exact weighted_eval_satisfies_condition h _) (fun f l => by rw [e]; exact weighted_eval_symmetry_sign h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := symmetric_positive_definite_imaginary.lift_equiv_from_images h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weighted_eval_definition, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (complex_exp_ne_zero_complex_exponential_fundamentals _)

end matrix_quadratic_forms_2
