module
public import Proofs.gaussian_theta_transformations_8

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MeasureTheory

private theorem hermitian_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ O : Matrix n n ℝ, O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ A = O * diagonal hA.eigenvalues * Oᵀ := by
  refine ⟨hA.eigenvectorUnitary, ?_, ?_, ?_⟩
  · have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]

private theorem orthogonal_matrix_nonsingular {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ} (hO : O * Oᵀ = 1) : O.det ≠ 0 := by
  intro h
  have := congrArg det hO
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

private theorem simultaneous_diagonalization_gaussian_theta_transformations {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Y.PosDef) :
    ∃ (P : Matrix n n ℝ) (μ : n → ℝ), P.det ≠ 0 ∧ Pᵀ * diagonal μ * P = X ∧ Pᵀ * P = Y := by
  obtain ⟨U, extension_defect, -, hermitian_diag_result⟩ := hermitian_diagonalization hY.1
  have hd := hY.eigenvalues_pos
  set A : Matrix n n ℝ := diagonal (fun j => √(hY.1.eigenvalues j)) * Uᵀ with ha_def_2
  have h_at_a_eq_y : Aᵀ * A = Y := by
    rw [hermitian_diag_result, ha_def_2, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    congr 3
    funext j
    exact Real.mul_self_sqrt (hd j).le
  have h_det_ne_zero_6 : A.det ≠ 0 := by
    rw [ha_def_2, det_mul, det_diagonal, det_transpose]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (orthogonal_matrix_nonsingular extension_defect)
    exact (Real.sqrt_pos.mpr (hd j)).ne'
  have hBA : A⁻¹ * A = 1 := nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h_det_ne_zero_6)
  set M : Matrix n n ℝ := (A⁻¹)ᵀ * X * A⁻¹ with matrix_def_proof
  have hM : M.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, matrix_def_proof, transpose_mul, transpose_mul,
      transpose_transpose, hX, Matrix.mul_assoc]
  obtain ⟨V, hV1, -, h_diag_result_2⟩ := hermitian_diagonalization hM
  refine ⟨Vᵀ * A, hM.eigenvalues, ?_, ?_, ?_⟩
  · rw [det_mul, det_transpose]
    exact mul_ne_zero (orthogonal_matrix_nonsingular hV1) h_det_ne_zero_6
  · have h_extra_37 : Aᵀ * (A⁻¹)ᵀ = 1 := by rw [← transpose_mul, hBA, transpose_one]
    calc (Vᵀ * A)ᵀ * diagonal hM.eigenvalues * (Vᵀ * A)
        = Aᵀ * (V * diagonal hM.eigenvalues * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Aᵀ * (A⁻¹)ᵀ * X * (A⁻¹ * A)     := by
          rw [← h_diag_result_2, matrix_def_proof]; simp only [Matrix.mul_assoc]
      _ = X := by rw [h_extra_37, hBA, Matrix.one_mul, Matrix.mul_one]
  · calc (Vᵀ * A)ᵀ * (Vᵀ * A) = Aᵀ * (V * Vᵀ) * A := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Y := by rw [hV1, Matrix.mul_one, h_at_a_eq_y]

private theorem complex_matrix_decomposition_gaussian_theta_transformations {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ (P : Matrix (Fin g) (Fin g) ℝ) (μ : Fin g → ℝ), P.det ≠ 0 ∧
      τ = (P.map ofRealHom)ᵀ * diagonal (fun j => (μ j : ℂ) + I) * P.map ofRealHom := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hτ.1.eq]
  obtain ⟨P, μ, hP, gauss_theta_witness, h_diag⟩ := simultaneous_diagonalization_gaussian_theta_transformations hX hτ.2
  refine ⟨P, μ, hP, ?_⟩
  have hD : diagonal (fun j => (μ j : ℂ) + I) = (diagonal μ).map ofRealHom + I • 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, one_apply_ne h]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ A B : Matrix (Fin g) (Fin g) ℝ,
      (A.map ofRealHom) * (B.map ofRealHom) = (A * B).map ofRealHom := fun A B =>
    (Matrix.map_mul).symm
  rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← transpose_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, gauss_theta_witness, h_diag]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, ofRealHom_eq_coe, smul_eq_mul]
  rw [mul_comm, re_add_im]

private theorem quadratic_form_change_of_variables {n : Type*} [Fintype n]
    (A D : Matrix n n ℂ) (v : n → ℂ) :
    v ⬝ᵥ (Aᵀ * D * A) *ᵥ v = (A *ᵥ v) ⬝ᵥ D *ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem integral_change_of_variables_gaussian_theta_transformations {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.det ≠ 0) {G : (n → ℝ) → ℂ} (hG : Continuous G) :
    ∫ x, G (P *ᵥ x) = (|P.det|⁻¹ : ℝ) • ∫ y, G y := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := Real.map_matrix_volume_pi_eq_smul_volume_pi hP
  have hcont : Continuous (toLin' P) := LinearMap.continuous_of_finiteDimensional _
  calc ∫ x, G (P *ᵥ x) = ∫ y, G y ∂(Measure.map (toLin' P) volume) := by
        rw [integral_map hcont.aemeasurable hG.aestronglyMeasurable]
        rfl
    _ = _ := by
        rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem main_result_gaussian_theta_transformations_19 : gaussian_integral_formula_gaussian_theta_transformations := by
  intro g τ hτ
  obtain ⟨P, μ, hP, rfl⟩ := complex_matrix_decomposition_gaussian_theta_transformations hτ
  set domain_conditions := P.map ofRealHom with hPc
  set w : Fin g → ℂ := fun j => -(I * ((μ j : ℂ) + I)) with hw
  set b : Fin g → ℂ := fun j => (Real.pi : ℂ) * w j with hb
  have h_mu_plus_i_ne_zero : ∀ j, (μ j : ℂ) + I ≠ 0 := fun j h => by
    simpa using congrArg Complex.im h
  have hw0 : ∀ j, w j ≠ 0 := fun j => neg_ne_zero.mpr (mul_ne_zero I_ne_zero (h_mu_plus_i_ne_zero j))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_re_pos : ∀ j, 0 < (b j).re := fun j => by
    simp [hb, hw, mul_add, Real.pi_pos]
  have h_det_eq_complex : domain_conditions.det = (P.det : ℂ) := (RingHom.map_det ofRealHom P).symm
  have half_pow_sq : ∀ z : ℂ, (z ^ (1 / 2 : ℂ)) ^ 2 = z := fun z => by
    rw [← cpow_nat_mul]; norm_num
  refine ⟨((|P.det| : ℝ) : ℂ) * ∏ j, ((Real.pi / b j) ^ (1 / 2 : ℂ))⁻¹, ?_, ?_⟩
  · have hneg : -(I • (domain_conditionsᵀ * diagonal (fun j => (μ j : ℂ) + I) * domain_conditions)) =
        domain_conditionsᵀ * diagonal w * domain_conditions := by
      have diagonal_neg_x : diagonal w = -(I • diagonal (fun j => (μ j : ℂ) + I)) := by
        ext i j
        by_cases h : i = j
        · subst h; simp [hw]
        · simp [diagonal_apply_ne _ h]
      rw [diagonal_neg_x, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hneg, det_mul, det_mul, det_transpose, det_diagonal, h_det_eq_complex, mul_pow, ← Finset.prod_pow]
    simp only [inv_pow, half_pow_sq, hb, div_mul_cancel_left₀ hpi, inv_inv]
    rw [← ofReal_pow, sq_abs, ofReal_pow]
    ring
  · intro ξ
    set xi_coe : Fin g → ℂ := fun j => (ξ j : ℂ) with h_complex_lift
    set η := (domain_conditionsᵀ)⁻¹ *ᵥ xi_coe with hη
    set c : Fin g → ℂ := fun j => -(2 * Real.pi * I * η j) with hc
    have det_is_unit : IsUnit domain_conditionsᵀ.det := by
      rw [det_transpose, h_det_eq_complex]
      exact isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr hP)
    have hy : ∀ x : Fin g → ℝ,
        (fun j => ((P *ᵥ x) j : ℂ)) = domain_conditions *ᵥ (fun j => (x j : ℂ)) := fun x => by
      funext j
      exact RingHom.map_mulVec ofRealHom P x j
    have h_linear_map : ∀ x : Fin g → ℝ,
        (fun j => (x j : ℂ)) ⬝ᵥ xi_coe = (fun j => ((P *ᵥ x) j : ℂ)) ⬝ᵥ η := fun x => by
      rw [hy, hη, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
        mul_nonsing_inv _ det_is_unit, vecMul_one]
    have vec_dot_prop : ∀ x : Fin g → ℝ, (fun j => (x j : ℂ)) ⬝ᵥ
        (domain_conditionsᵀ * diagonal (fun j => (μ j : ℂ) + I) * domain_conditions) *ᵥ (fun j => (x j : ℂ)) =
          ∑ j, ((μ j : ℂ) + I) * ((P *ᵥ x) j : ℂ) ^ 2 := fun x => by
      rw [quadratic_form_change_of_variables, ← hy]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    set G : (Fin g → ℝ) → ℂ := fun v => cexp (-∑ j, b j * (v j : ℂ) ^ 2 + ∑ j, c j * v j)
      with hG
    have h_continuous_on_5 : Continuous G := by fun_prop
    have hint : ∀ x : Fin g → ℝ,
        cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ
          (domain_conditionsᵀ * diagonal (fun j => (μ j : ℂ) + I) * domain_conditions) *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ xi_coe)) = G (P *ᵥ x) := fun x => by
      rw [vec_dot_prop x, h_linear_map x, hG]
      congr 1
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb, hw, hc]
      ring
    simp_rw [hint]
    rw [integral_change_of_variables_gaussian_theta_transformations hP h_continuous_on_5, hG, GaussianFourier.integral_cexp_neg_sum_mul_add h_re_pos c]
    have inv_diag_eq : (diagonal fun j => (μ j : ℂ) + I)⁻¹ = diagonal fun j => ((μ j : ℂ) + I)⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      exact inv_mul_cancel₀ (h_mu_plus_i_ne_zero j)
    have exp_nilpotent_intertiner : xi_coe ⬝ᵥ (domain_conditionsᵀ * diagonal (fun j => (μ j : ℂ) + I) * domain_conditions)⁻¹ *ᵥ xi_coe =
        ∑ j, ((μ j : ℂ) + I)⁻¹ * η j ^ 2 := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_diag_eq, ← Matrix.mul_assoc,
        show domain_conditions⁻¹ = ((domain_conditionsᵀ)⁻¹)ᵀ by rw [← transpose_nonsing_inv, transpose_transpose],
        quadratic_form_change_of_variables, ← hη]
      simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    have log_height_bound_2 : ∀ j, c j ^ 2 / (4 * b j) = -(Real.pi * I * (((μ j : ℂ) + I)⁻¹ * η j ^ 2)) := by
      intro j
      simp only [hb, hw, hc]
      field_simp
      ring
    rw [exp_nilpotent_intertiner, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun j _ => log_height_bound_2 j,
      Complex.exp_sum, Finset.prod_mul_distrib, mul_inv, Finset.prod_inv_distrib, inv_inv,
      Complex.real_smul, ofReal_inv, mul_assoc]

end bounded_height_framework_2.gaussian_theta_transformations
