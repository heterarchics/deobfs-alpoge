module
public import Proofs.gaussian_theta_transformations_13

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private def generic_matrix_def (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (derivation_index_type g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def determinant_minus_correction_polynomial (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (b : derivation_rank_kernel_structure g M) (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    MvPolynomial (derivation_index_type g M) ℂ :=
  rename Sum.inl B * (generic_matrix_def I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma correction_polynomial_commutes_with_ring_map (φ : ℂ →+* ℂ) (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (b : derivation_rank_kernel_structure g M) (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    (determinant_minus_correction_polynomial I b A B).map φ = determinant_minus_correction_polynomial I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (generic_matrix_def (M := M) I) = generic_matrix_def I := by
    ext s t
    cases t <;> simp [generic_matrix_def]
  simp only [determinant_minus_correction_polynomial, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma det_eval_equals_eval_det (x : derivation_index_type g M → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    eval x (generic_matrix_def I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [generic_matrix_def]

private lemma correction_polynomial_eval_expansion (x : derivation_index_type g M → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M)
    (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    eval x (determinant_minus_correction_polynomial I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [determinant_minus_correction_polynomial, eval_rename, det_eval_equals_eval_det]

private lemma determinant_formula_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    extended_jacobian_determinant M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I s)) fun j => derivative_component M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I s)) fun j => derivative_component M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have boolean_component_weight : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have left_kernel_of_one_minus_eps : extended_jacobian_determinant M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [extended_jacobian_determinant]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, derivative_component]
      field_simp
  rw [left_kernel_of_one_minus_eps, Matrix.det_mul_row, boolean_component_weight]

private lemma weighted_determinant_formula (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    (∏ s, ε (I s)) * extended_jacobian_determinant M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ (I s))) fun j =>
          ε (I s) * derivative_component M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ (I s))) fun j => derivative_component M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ (I s))) fun j =>
        ε (I s) * derivative_component M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [determinant_formula_gaussian_theta_transformations, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma correction_polynomial_vanishes_at_critical_point {I : Option (Fin g) → derivation_rank_kernel_structure g M}
    {b : derivation_rank_kernel_structure g M} {A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ}
    (h : functional_equation_condition M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : symmetric_positive_definite_imag τ)
    (z : Fin g → ℂ) : eval (evaluation_map_gaussian_theta_transformations_3 M τ z) (determinant_minus_correction_polynomial I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have h_nonvanish := h τ hτ z
  rw [determinant_formula_gaussian_theta_transformations] at h_nonvanish
  rw [correction_polynomial_eval_expansion]
  apply mul_left_cancel₀ h2
  simp only [evaluation_map_gaussian_theta_transformations_3, Function.comp_def, Sum.elim_inl, Sum.elim_inr, theta_function_gaussian_theta_transformations_2,
    theta_series_zero_linear_term] at h_nonvanish ⊢
  linear_combination h_nonvanish

theorem main_implication_vanishing_transfer : main_implication_gaussian_theta_transformations_4 := by
  intro g M hM h_sum_eq_9 φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have boolean_component_weight := h_sum_eq_9 φ k hk hφ σ hσ (determinant_minus_correction_polynomial I b A B)
    (correction_polynomial_vanishes_at_critical_point hAB) τ' hτ' z
  rw [correction_polynomial_commutes_with_ring_map, correction_polynomial_eval_expansion] at boolean_component_weight
  rw [weighted_determinant_formula]
  simp only [twisted_evaluation_map_gaussian_theta_transformations_3, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    twisted_theta_function] at boolean_component_weight ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * boolean_component_weight
private lemma multivariate_poly_vanishes_implies_rational_zero {g M : ℕ} (hM : 0 < M) (exp_nilpotent_intertiner : summability_and_hassum_property g M)
    (h_det_bound : integrality_and_symmetry_property g M) (huniq : rational_matrix_uniqueness g)
    (Q : MvPolynomial (derivation_index_type g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → ∀ z, eval (evaluation_map_gaussian_theta_transformations_3 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : polynomial_evaluation_via_tsum Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun galois_representation_structure_sigma_decomposition_and_lattice => polynomial_evaluation_via_tsum Q galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro galois_representation_structure_sigma_decomposition_and_lattice hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (h_det_bound hM m galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := exp_nilpotent_intertiner hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem main_result_implication : main_implication_gaussian_theta_transformations_5 := by
  intro g M hM exp_nilpotent_intertiner h_det_bound huniq h_const_apply φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := h_const_apply φ k hk hφ σ hσ Q τ' z hτ'
  simp only [multivariate_poly_vanishes_implies_rational_zero hM exp_nilpotent_intertiner h_det_bound huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end bounded_height_framework.gaussian_theta_transformations
