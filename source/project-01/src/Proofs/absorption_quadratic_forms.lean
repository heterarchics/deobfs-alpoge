import Proofs.theta_function_smoothness

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : analytic_cover_structure g q m C Γ} {Y' : analytic_cover_structure g q m' C' Γ}

private theorem absorption_matrix_quadratic_forms {Ω : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) (β : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) (l) :
    sqrt_eight_lambda_eta 1 (16 • lattice_span l) (sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω)) = sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω) := by
  funext x
  obtain ⟨w, hw⟩ := m_smul_in_image β
  have e : 16 • lattice_span l = lattice_span ((16 : ℤ) • l) := by
    rw [embed_int_smul, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [sqrt_eight_lambda_eta, e, theta_quasi_periodicity_complex_exponential_fundamentals sym_implies, ← exp_int_one, ← ex_additive_law, ← ex_additive_law, ← mul_assoc, ← ex_additive_law, ← sym_smul_left_theta_exponential_symmetry,
    show (2 : ℝ) • scaled_y0 β = lattice_span w from hw, sym_of_embed_pair_formula]
  refine (congrArg (· * _) ((ex_periodic_mod_two (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans ex_zero)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem analytic_cover_structure.linear_map_compatibility_dense_set_cover_map.existence_of_G_from_sym_form {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.linear_map_compatibility_dense_set_cover_map Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) (linear : ∀ a, affine_transform Ω (W a) = T *ᵥ affine_transform Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = lattice_span l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.equivariant_ratio_condition Y' (4 ^ j) (Y.unit_graph_submodule Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (nonvanishing_of_nonzero_coefficients sym_implies even_two two_ne_zero 0)
  rw [theta_shift_identity_matrix_quadratic_forms_2 sym_implies] at hβ
  replace hβ : sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have root_string_dot_product_identity (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [sym_smul_left_theta_exponential_symmetry, sym_smul_right_theta_exponential_symmetry, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.spanning_property_scaled.smooth_periodic_is_polynomial j (F := fun x => Y'.ψ i (r • U x) * sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω) (r • W x)) ?_ fun l hl => ?_
    · have c_prime_is_valid := structure_differentiable_at_zero.prod_2 (k := 1) Y.cover.symm_implies (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.symm_implies, sym_implies⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.spanning_property_scaled.isTheta i).1, sym_implies.c_prime_is_valid.sqrt_eight_lambda_eta sym_implies _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [omega_form_smul, linear', smul_mulVec],
          fun a => by simp [omega_form_smul, linear, smul_mulVec]⟩)
        fun a b => by simpa using root_string_dot_product_identity a b
      simpa using c_prime_is_valid
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.spanning_property_scaled.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (absorption_matrix_quadratic_forms sym_implies β l') (r • W x)
      rw [← p, ← p', sqrt_eight_lambda_eta, sqrt_eight_lambda_eta.eq_1 1 (16 • U l), sqrt_eight_lambda_eta.eq_1 1 (16 • lattice_span l'), ← root_string_dot_product_identity, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, ex_additive_law]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.variable_inclusion_map_substitution_polynomial_construction a) (Q i) = sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω) (W (16 • a)) * Y'.variable_inclusion_map_substitution_polynomial_construction (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.coordinate_vector_nonzero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := cover_map_proportional_iff.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := cover_map_proportional_iff.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (sqrt_eight_lambda_eta 1 (scaled_y0 β) (relation_data_fast_growing_bounds_algebraic Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.variable_inclusion_map_substitution_polynomial_construction a = fun i => c * Y.variable_inclusion_map_substitution_polynomial_construction b i from funext hc, eval_homogeneous_scaling_matrix_quadratic_forms_3 (hQ i),
      value', hc']
    ring

end matrix_quadratic_forms_2
