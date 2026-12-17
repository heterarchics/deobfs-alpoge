import Proofs.integral_symplectic_embedding
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def main_conjunction_structure (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, data_structure_height_bounds_and_theta_series_approximation W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem bound_witness (u : IsUnit ψ.det) (u' : IsUnit χ.det) (matrix_determinant_diophantine_approximation : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : data_structure_height_bounds_and_theta_series_approximation W A) (fourier_transform_sum_b_identity : data_structure_height_bounds_and_theta_series_approximation W B) (col_dot_symm : data_structure_height_bounds_and_theta_series_approximation W C) (indicator_vec : data_structure_height_bounds_and_theta_series_approximation W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (complex_analytic_bound : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (height_of_evaluation : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    main_conjunction_structure (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, index_three, bound_iterated, k_leq_R_bound⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities (And.intro fourier_transform_sum_b_identity (And.intro col_dot_symm indicator_vec))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((k_leq_R_bound i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast matrix_determinant_diophantine_approximation
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem approx_trace_zero {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem structure_factorization_bound.conditional_select {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : structure_factorization_bound W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.period_domain_implies_product_expansion, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.construct_vector_from_key]; simp

theorem index_type_constructor [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (cayley_transform_cayley_transform_exponential : permutation_coding_structure (R C)) (hG : subspace_data_structure G) (b : adjoint_pair_integral_symplectic_embedding G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (matrix_determinant_diophantine_approximation : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : structure_factorization_bound W χ 1 σ σ') (m' : structure_factorization_bound W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (choice_q_H_pi_bound : B * B ≤ T) (T1 : 1 ≤ T) (m_divisible_by_three : T ≤ W) (choice_cp_log_q_bound : d ≤ W)
    (le_H_plus_one_times_pi : Fintype.card n' ≤ W) (h : subspace_data_structure Q) (sj : adjoint_pair_integral_symplectic_embedding (R ψ) j (-j)) (x : structure_idempotent_commutation ψ a Q j B e) (x' : structure_idempotent_commutation ψ a Q j B e')
    (ln : ∀ π, structure_idempotent_commutation ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), structure_factorization_bound W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : main_conjunction_structure ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, two_pow_le_ack_three, -, ad_H_is_diagonalizable, -, prime_bound_3, -⟩ := probability_x h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 choice_q_H_pi_bound
  obtain ⟨π', s', q0, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, -, pointwise_has_witness, -, bounded_solvability⟩ := probability_x h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 choice_q_H_pi_bound
  have w : (2 : ℚ) ≤ W := by exact_mod_cast matrix_determinant_diophantine_approximation
  have w_of_EE_identity : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have W_cubed_zero : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have w_of_WEx_identity : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans W_cubed_zero
  have W_Ex_zero_if_EE_eigen : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have weight_condition_commute_frobenius := (x'.d.mul x.d).mono (choice_q_H_pi_bound.trans m_divisible_by_three)
  have d0 : ∀ {a b : Type}, data_structure_height_bounds_and_theta_series_approximation (W ^ 5) (0 : Matrix a b ℚ) := (integral_one_iff.2 fun _ _ => zero_mem _).mono (by omega)
  have coefficient_with_base : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have eval_zero_iff : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (P_idempotent h (x.e_is_idempotent h k sj) (x'.e_is_idempotent h k sj) (R_mul_integral_symplectic_embedding.symm.trans (congrArg R x.i)) (R_mul_integral_symplectic_embedding.symm.trans (congrArg R x'.i))).1
    rw [← R_mul_integral_symplectic_embedding, R_trace_eq_trace] at this
    rw [coefficient_with_base, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have fintype_instance : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have left_comp_is_lie_hom : R (e' * e) * j = j * R (e' * e) := by rw [R_mul_integral_symplectic_embedding]; exact (Commute.mul_right x'.matrix_conjugate x.matrix_conjugate).symm
  have dg : ∀ A A' : Matrix n n ℚ, data_structure_height_bounds_and_theta_series_approximation (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      main_conjunction_structure ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A => bound_witness u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (bounded_by_one_identity.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [a_le_t_minus_invR_times_J_with_Q]) ackermann_bound_by_A (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (le_H_plus_one_times_pi.trans w_of_EE_identity))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (weight_condition_commute_frobenius.mono w_of_EE_identity) (by rw [ad_H_is_diagonalizable, module_finite_bound z, sub_zero]) fintype_instance left_comp_is_lie_hom (eval_zero_iff.trans (Nat.cast_le.2 w_of_EE_identity))
  obtain ⟨K, Y, t, y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', integer_matrix_one, total_scale, power_p_minus_one_in_closure, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, structure_factorization_bound W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.conditional_select.1]
  have f1 := (f y p1).trans y.conditional_select.1
  have f2 := (f y two_pow_le_ack_three).trans (Matrix.zero_mul _)
  have l_fixes_vector_c := (f y' q_bracket_bound).trans y'.conditional_select.1
  have bracket_mul_vec_commute_phi := (f y' ev_negation_identity).trans (Matrix.zero_mul _)
  have bracket_c_a_zero : Y * e = Y := by rw [← y.conditional_select.2, Matrix.mul_assoc, p2]
  have G_property_6 : π' * (e' * e) = 0 := by rw [← mul_assoc, pm_identity, four_arg_typed_product]
  have G_property_7 : Y' * (e' * e) = 0 := by rw [← y'.conditional_select.2, Matrix.mul_assoc, G_property_6, Matrix.mul_zero]
  have g_satisfies_property_8 : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, G_property_6, sub_zero, one_mul, ad_H_is_diagonalizable]
  have g_satisfies_property_9 : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.conditional_select.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have submonoid_element_is_nonsingular : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    aeval_intertwining (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (cayley_transform_cayley_transform_exponential.invertible_diagonalization hG b (y2.sub_left total_scale) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, structure_factorization_bound W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.period_domain_implies_product_expansion, R_mul_integral_symplectic_embedding, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using submonoid_element_is_nonsingular c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bad_reduction_condition y.construct_vector_from_key, Matrix.one_mul]
      have c := approx_trace_zero (z := R a ^ i * j) (R_mul_integral_symplectic_embedding.symm.trans (congrArg R ad_H_is_diagonalizable)) (R_mul_integral_symplectic_embedding.symm.trans (congrArg R pointwise_has_witness))
        (R_mul_integral_symplectic_embedding.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, two_pow_le_ack_three, sub_zero])))
        (R_mul_integral_symplectic_embedding.symm.trans (congrArg R (by rw [sub_mul, G_property_6, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (R_mul_integral_symplectic_embedding.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans R_mul_integral_symplectic_embedding)) i).mul_left left_comp_is_lie_hom.symm)
      have := ty i
      simp only [R_mul_integral_symplectic_embedding, rat_to_real_matrix_sub, R_pow_integral_symplectic_embedding, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.matrix_conjugate, ← x'.matrix_conjugate, g y one_le_y_x h_zero_set_cover, g y' integer_matrix_one power_p_minus_one_in_closure] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((weight_condition_commute_frobenius.add (y'.seminorm_vanishes_on_j.mul y.vanishing_on_invertible_R_matrices)).mono W_cubed_zero) ?_ ?_ ?_ (.trans ?_ W_Ex_zero_if_EE_eigen)
    · rw [add_mul, mul_add, mul_add, g_satisfies_property_8, ← Matrix.mul_assoc _ K', g_satisfies_property_9, Matrix.mul_assoc K, G_property_7, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.construct_vector_from_key]
      simp [y.period_domain_implies_product_expansion]
    · rw [mul_add, add_mul, fintype_instance, ← Matrix.mul_assoc, l_fixes_vector_c, Matrix.mul_assoc, bracket_c_a_zero]
    · rw [rat_to_real_matrix_add, add_mul, mul_add, left_comp_is_lie_hom, R_mul_integral_symplectic_embedding (A := K'), Matrix.mul_assoc, def_delta_weighted_term, ← Matrix.mul_assoc, ← power_p_minus_one_in_closure, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, l_fixes_vector_c, bracket_mul_vec_commute_phi, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.transformed_trace_formula y'
    rw [coefficient_with_base] at eval_zero_iff ⊢
    simpa [c] using add_le_add eval_zero_iff this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (R_mul_integral_symplectic_embedding.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (R_mul_integral_symplectic_embedding.symm.trans ((congrArg R b).trans rat_to_real_matrix_zero)) i l)) i
  obtain rfl := lift_factorization_existence (bad_reduction_condition y.construct_vector_from_key) (h_zero_set_cover.symm.trans ((g f1 f2 ty).trans (submonoid_element_is_nonsingular one_le_y_x _)))
  obtain rfl := lift_factorization_existence (bad_reduction_condition y'.construct_vector_from_key) (power_p_minus_one_in_closure.symm.trans ((g l_fixes_vector_c bracket_mul_vec_commute_phi ty').trans (submonoid_element_is_nonsingular integer_matrix_one _)))
  have h_val_eq_max : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine bound_witness u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (weight_condition_commute_frobenius.mono w_of_EE_identity) ((y'.seminorm_vanishes_on_j.mul m.vanishing_on_invertible_R_matrices).mono w_of_WEx_identity)
    ((m'.seminorm_vanishes_on_j.mul y.vanishing_on_invertible_R_matrices).mono w_of_WEx_identity) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨fintype_instance, by rw [← Matrix.mul_assoc, l_fixes_vector_c], by rw [Matrix.mul_assoc, bracket_c_a_zero]⟩ ⟨left_comp_is_lie_hom, ?_, ?_, by simp⟩
    (eval_zero_iff.trans (Nat.cast_le.2 w_of_EE_identity)) ((m.transformed_trace_formula y').trans h_val_eq_max) ((y.transformed_trace_formula m').trans h_val_eq_max) (by simp)
  · rw [g_satisfies_property_8, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.construct_vector_from_key]; simp [y.period_domain_implies_product_expansion]
  · rw [← Matrix.mul_assoc, g_satisfies_property_9]; simp
  · rw [Matrix.mul_assoc, G_property_7]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.construct_vector_from_key]; simp [m.period_domain_implies_product_expansion]
  · simp only [hU, R_mul_integral_symplectic_embedding, ← Matrix.mul_assoc, power_p_minus_one_in_closure, Matrix.mul_assoc _ (R σ') (R σ), bad_reduction_condition m.construct_vector_from_key, Matrix.mul_one]
  · simp only [hU', R_mul_integral_symplectic_embedding, Matrix.mul_assoc, def_delta_weighted_term, ← Matrix.mul_assoc (R τ') (R τ), bad_reduction_condition m'.construct_vector_from_key, Matrix.one_mul]
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
