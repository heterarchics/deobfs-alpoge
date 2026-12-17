import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

open scoped Kronecker

variable {g : ℕ}

private def left_J_negation (T : matrix_over g ℝ) : matrix_over g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def right_J_negation (T : matrix_over g ℝ) : matrix_over g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def left_J_row_polynomial (i k : topologically_generates g) : MvPolynomial (topologically_generates g × topologically_generates g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def right_J_column_polynomial (l j : topologically_generates g) : MvPolynomial (topologically_generates g × topologically_generates g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def bilinear_J_product_polynomial (a b : topologically_generates g × topologically_generates g) : MvPolynomial (topologically_generates g × topologically_generates g) ℝ :=
  left_J_row_polynomial a.1 b.1 * right_J_column_polynomial b.2 a.2

private theorem kronecker_product_decomposition (T : matrix_over g ℝ) :
    generic_lower_right_block bilinear_J_product_polynomial T = left_J_negation T ⊗ₖ (right_J_negation T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [generic_lower_right_block, bilinear_J_product_polynomial, left_J_row_polynomial, right_J_column_polynomial, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, left_J_negation,
    right_J_negation, Matrix.neg_apply, Matrix.mul_apply]

private def symplectic_group_hom_to_matrix (g : ℕ) : multiplicative_submultiplicative g →* Matrix (topologically_generates g × topologically_generates g) (topologically_generates g × topologically_generates g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def commutator_linear_map_symmetric_matrix_foundation (g : ℕ) : matrix_over g ℝ →ₗ[ℝ] Matrix (topologically_generates g × topologically_generates g) (topologically_generates g × topologically_generates g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem symplectic_hom_action_on_bilinear_form (γ : multiplicative_submultiplicative g) (b : matrix_over g ℤ) :
    symplectic_group_hom_to_matrix g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [symplectic_group_hom_to_matrix, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem commutator_map_action (a b : matrix_over g ℝ) :
    commutator_linear_map_symmetric_matrix_foundation g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [commutator_linear_map_symmetric_matrix_foundation, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem kronecker_product_positive_definite (T : matrix_over g ℝ) (hT : complex_structure_condition_symmetric_matrix_foundation T) :
    (left_J_negation T ⊗ₖ (right_J_negation T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have h_diag_im_lower_bound : (left_J_negation T).PosDef := hpos
  have hmul : left_J_negation T * right_J_negation T = 1 := by
    simp only [left_J_negation, right_J_negation, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact h_diag_im_lower_bound.kronecker h_diag_im_lower_bound.inv.transpose

private theorem int_symplectic_map_cast_to_real (γ : multiplicative_submultiplicative g) :
    (symplectic_group_hom_to_matrix g γ).map (Int.cast : ℤ → ℝ) = coord_is_special ℝ γ ⊗ₖ (coord_is_special ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [symplectic_group_hom_to_matrix, coord_is_special]

private theorem matrix_in_symplectic_group (γ : multiplicative_submultiplicative g) : coord_is_special ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have left_kernel_of_one_minus_eps : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [coord_is_special, Matrix.map_mul_intCast, transpose_map, left_kernel_of_one_minus_eps] using h

private theorem conj_inverse_mul_self (γ : multiplicative_submultiplicative g) : coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ = 1 := by
  simp only [coord_is_special]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem kronecker_conjugation_invariance (A C T : matrix_over g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (left_J_negation (A * T * C) ⊗ₖ (right_J_negation (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      left_J_negation T ⊗ₖ (right_J_negation T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [left_J_negation, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (right_J_negation (A * T * C))ᵀ * Cᵀ = (C * right_J_negation (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [right_J_negation, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem symplectic_action_preserves_kronecker_form (γ : multiplicative_submultiplicative g) (T : matrix_over g ℝ) :
    ((symplectic_group_hom_to_matrix g γ).map (Int.cast : ℤ → ℝ))ᵀ * generic_lower_right_block bilinear_J_product_polynomial (conjugate_by_gamma_group_action_analytic_solution ℝ γ T) *
      (symplectic_group_hom_to_matrix g γ).map (Int.cast : ℤ → ℝ) = generic_lower_right_block bilinear_J_product_polynomial T := by
  rw [int_symplectic_map_cast_to_real, kronecker_product_decomposition, kronecker_product_decomposition]
  exact kronecker_conjugation_invariance _ _ T (conj_inverse_mul_self γ) (SymplecticGroup.mem_iff'.mp (matrix_in_symplectic_group γ))
    (SymplecticGroup.mem_iff.mp (matrix_in_symplectic_group γ⁻¹))

private theorem frechet_deriv_kronecker_product_symmetric_matrix_foundation (F : upper_triangle_function g → matrix_over g ℝ) (v w : upper_triangle_function g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    matrix_fderiv ℝ (fun y => left_J_negation (F y) ⊗ₖ (right_J_negation (F y))ᵀ) v w =
      left_J_negation (matrix_fderiv ℝ F v w) ⊗ₖ (right_J_negation (F v))ᵀ + left_J_negation (F v) ⊗ₖ (right_J_negation (matrix_fderiv ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [matrix_fderiv, of_apply, kroneckerMap_apply, transpose_apply, left_J_negation, right_J_negation,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem kronecker_anticommutator_identity (T D : matrix_over g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    left_J_negation D ⊗ₖ (right_J_negation T)ᵀ + left_J_negation T ⊗ₖ (right_J_negation D)ᵀ =
      left_J_negation T ⊗ₖ (right_J_negation T)ᵀ * commutator_linear_map_symmetric_matrix_foundation g (-(T * D)) := by
  have comp_matrix_eq : left_J_negation T * -(T * D) = left_J_negation D := by
    simp only [left_J_negation, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have prod_ne_zero_2 : -(T * D) * right_J_negation T = -right_J_negation D := by
    have h_d_in_adjoin : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [right_J_negation, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, h_d_in_adjoin, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [commutator_linear_map_symmetric_matrix_foundation, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [comp_matrix_eq, ← transpose_mul, prod_ne_zero_2]
  ext a b
  simp [kroneckerMap_apply]

theorem main_theorem_symmetric_matrix_foundation_3 : product_representation_implication := by
  intro _ hJ1 _ modular_estimates_2 conjecture_main_3 g
  refine ⟨{ ρ := symplectic_group_hom_to_matrix g, to_matrix_map := commutator_linear_map_symmetric_matrix_foundation g, Hp := bilinear_J_product_polynomial, pos := ?_, inv := ?_, shift_deriv := ?_ },
    symplectic_hom_action_on_bilinear_form, commutator_map_action⟩
  · intro v boolean_component_weight
    rw [kronecker_product_decomposition]
    exact kronecker_product_positive_definite _ (hJ1 g (sym v) boolean_component_weight).2.1
  · intro γ v boolean_component_weight
    rw [((modular_estimates_2 g).2.2 γ).2 v boolean_component_weight]
    exact symplectic_action_preserves_kronecker_form γ (upper_to_real_block v)
  · intro v boolean_component_weight w
    obtain ⟨hI, hpp⟩ := conjecture_main_3 g v boolean_component_weight w
    have hsq : upper_to_real_block v * upper_to_real_block v = -1 := (hJ1 g (sym v) boolean_component_weight).2.1.1
    have hD : matrix_fderiv ℝ upper_to_real_block v w * upper_to_real_block v + upper_to_real_block v * matrix_fderiv ℝ upper_to_real_block v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => upper_to_real_block y a b) v := fun a b =>
      ((modular_estimates_2 g).2.1 a b v boolean_component_weight).differentiableAt
    simp_rw [kronecker_product_decomposition]
    rw [frechet_deriv_kronecker_product_symmetric_matrix_foundation upper_to_real_block v w hdiff, hI]
    exact kronecker_anticommutator_identity _ _ hsq hD

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
