import Proofs.quadratic_form_identities_2

noncomputable section

open Metric
open scoped ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.evaluation_matrix_decomposition

open bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.jacobian_and_gram_matrices bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.inner_product_identities_2

variable {N n : ℕ}

theorem evaluation_cons_decomposition (C : Pair N n) (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (y : complex_vector_main_multivariable_approximation N)
    (z : ℂ) : C.eval_variable_type y (weighted_sum_by_matrix U c z) =
      Fin.cons (C.eval_variable_type y (c z) 0) fun j => ∑ a, U z j a • C.eval_variable_type y (c z) a.succ := by
  unfold Pair.eval_variable_type
  congr 1
  funext j
  simp only [weighted_sum_by_matrix, field_evaluation_linear_combination, Fin.cons_succ]

theorem evaluation_invertible_matrix {C : Pair N n} {T : ℝ} {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R}
    {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L) {U : ℂ → Fin n → Fin n → ℂ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (det_bound_divisibility : (Matrix.of (U z)).det ≠ 0) : C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (X z) (weighted_sum_by_matrix U c z) := by
  refine ⟨(hX.1 z hz).1, ?_⟩
  have hd := (hX.1 z hz).2
  rw [evaluation_cons_decomposition, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v => L z 0 ⬝ᵥ v) hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
    hd, smul_eq_mul, dotProduct_zero] at h0
  have kernel_nonzero : ∀ a : Fin n, ((0 : Fin (n + 1)) = a.succ) = False := fun a => eq_false (Fin.succ_ne_zero a).symm
  simp only [kernel_nonzero, ite_false, ite_true, mul_zero, mul_one, Finset.sum_const_zero, add_zero] at h0
  have hs : Matrix.vecMul (fun j => g j.succ) (Matrix.of (U z)) = 0 := by
    funext a
    have h1 := congrArg (fun v => L z a.succ ⬝ᵥ v) hg
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_smul, dotProduct_sum,
      hd, smul_eq_mul, dotProduct_zero, Fin.succ_inj] at h1
    simpa [Matrix.vecMul, dotProduct, Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm] using h1
  have hz' := Matrix.eq_zero_of_vecMul_eq_zero det_bound_divisibility hs
  intro b
  exact Fin.cases h0 (fun j => congrFun hz' j) b

theorem inner_product_matrix_identity {C : Pair N n} (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (z : ℂ)
    (y : complex_vector_main_multivariable_approximation N) (ξ : complex_vector_main_multivariable_approximation C.P) : (fun j => ξ ⬝ᵥ eval_polynomial_family C.value y (weighted_sum_by_matrix U c z j)) =
      (Matrix.of (U z)).mulVec fun a => ξ ⬝ᵥ eval_polynomial_family C.value y (c z a) := by
  funext j
  show _ = ∑ a, U z j a * (ξ ⬝ᵥ eval_polynomial_family C.value y (c z a))
  simp only [weighted_sum_by_matrix, field_evaluation_linear_combination, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem main_bound_and_invertibility (hPL : regularity_conditions) {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.sos_certificate_condition δ φ h) {T : ℝ}
    {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {L : ℂ → Fin (n + 1) → complex_vector_main_multivariable_approximation C.P} (hX : C.orthonormal_frame_condition T X c L)
    (hX1 : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_vector (X z) = 1) {U : ℂ → Fin n → Fin n → ℂ}
    (det_bound_divisibility : ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0)
    (split_witness : ∀ z ∈ sphere (0 : ℂ) 1,
      (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (gram_matrix_from_jacobian C.value h L X z)) :
    (∀ z ∈ closedBall (0 : ℂ) 1, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (X z) (weighted_sum_by_matrix U c z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.eval_2 δ φ (X z) (eval_polynomial_family C.field (X z) (weighted_sum_by_matrix U c z j)) ≤ n ∧
        Real.exp (-φ (X z)) ≤ quadratic_form_entry (C.eval_variable_type (X z) (weighted_sum_by_matrix U c z)) := by
  have hbasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (X z) (weighted_sum_by_matrix U c z) := fun z hz =>
    evaluation_invertible_matrix hX hz (det_bound_divisibility z hz)
  refine ⟨hbasis, fun z hz => ?_⟩
  have hz' := sphere_subset_closedBall hz
  have hn1 := hX1 z hz
  refine (hc (X z) (hX.1 z hz').1 hn1).2 (weighted_sum_by_matrix U c z) (hbasis z hz') fun ξ hξ => ?_
  have h_analytic_at_11 : matrix_constructions.hermitian_matrix_from_polynomial h (X z) =
      Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (h i j) := by
    simp only [matrix_constructions.hermitian_matrix_from_polynomial, hn1, Complex.ofReal_one, div_one]
  rw [inner_product_matrix_identity, norm_mul_vec_identity, split_witness z hz, ← h_analytic_at_11, value_orthogonality_matrix_identity hPL hX hz' hξ]
  exact quadratic_form_conjTranspose_identity _ _ _

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.evaluation_matrix_decomposition
