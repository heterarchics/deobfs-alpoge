module
public import Proofs.symplectic_reduction_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma symplectic_block_relations_gaussian_theta_transformations_3 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev int_to_complex_matrix (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma int_to_complex_matrix_mul (P Q : Matrix (Fin g) (Fin g) ℤ) :
    int_to_complex_matrix (P * Q) = int_to_complex_matrix P * int_to_complex_matrix Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma int_to_complex_matrix_transpose_product {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (int_to_complex_matrix P)ᵀ * int_to_complex_matrix Q - (int_to_complex_matrix R)ᵀ * int_to_complex_matrix S = int_to_complex_matrix Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma int_to_complex_matrix_hermitian_eq_transpose (P : Matrix (Fin g) (Fin g) ℤ) :
    (int_to_complex_matrix P)ᴴ = (int_to_complex_matrix P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma skew_hermitian_decomposition {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma det_imag_normsq_identity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (lower_block_linear_action γ τ).det) (hW : (fractional_linear_transformation γ τ).IsSymm) :
    ((fractional_linear_transformation γ τ).map Complex.im).det *
      Complex.normSq (lower_block_linear_action γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := symplectic_block_relations_gaussian_theta_transformations_3 hγ
  have c1 := int_to_complex_matrix_transpose_product r1
  have c2 := int_to_complex_matrix_transpose_product r2
  have abs_le_one_cases := int_to_complex_matrix_transpose_product minimum_exponential_sum_implies_zero_derivative
  have main_result_step_three := int_to_complex_matrix_transpose_product fin24_to_fin4_integer_table
  set M := lower_block_linear_action γ τ with matrix_def_proof
  set N := upper_block_linear_action γ τ with card_def_2
  set W := fractional_linear_transformation γ τ with h_span
  have main_hypothesis_2 : W * M = N := by
    rw [h_span, fractional_linear_transformation, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (int_to_complex_matrix γ.toBlocks₂₁)ᵀ + (int_to_complex_matrix γ.toBlocks₂₂)ᵀ := by
      rw [matrix_def_proof, lower_block_linear_action, conjTranspose_add, conjTranspose_mul,
        int_to_complex_matrix_hermitian_eq_transpose, int_to_complex_matrix_hermitian_eq_transpose]
    have e2 : Nᴴ = τᴴ * (int_to_complex_matrix γ.toBlocks₁₁)ᵀ + (int_to_complex_matrix γ.toBlocks₁₂)ᵀ := by
      rw [card_def_2, upper_block_linear_action, conjTranspose_add, conjTranspose_mul,
        int_to_complex_matrix_hermitian_eq_transpose, int_to_complex_matrix_hermitian_eq_transpose]
    have g_inverse_lipschitz : Mᴴ * N - Nᴴ * M =
        τᴴ * ((int_to_complex_matrix γ.toBlocks₂₁)ᵀ * int_to_complex_matrix γ.toBlocks₁₁ -
          (int_to_complex_matrix γ.toBlocks₁₁)ᵀ * int_to_complex_matrix γ.toBlocks₂₁) * τ +
        τᴴ * ((int_to_complex_matrix γ.toBlocks₂₁)ᵀ * int_to_complex_matrix γ.toBlocks₁₂ -
          (int_to_complex_matrix γ.toBlocks₁₁)ᵀ * int_to_complex_matrix γ.toBlocks₂₂) +
        ((int_to_complex_matrix γ.toBlocks₂₂)ᵀ * int_to_complex_matrix γ.toBlocks₁₁ -
          (int_to_complex_matrix γ.toBlocks₁₂)ᵀ * int_to_complex_matrix γ.toBlocks₂₁) * τ +
        ((int_to_complex_matrix γ.toBlocks₂₂)ᵀ * int_to_complex_matrix γ.toBlocks₁₂ -
          (int_to_complex_matrix γ.toBlocks₁₂)ᵀ * int_to_complex_matrix γ.toBlocks₂₂) := by
      rw [e1, e2, matrix_def_proof, card_def_2, lower_block_linear_action, upper_block_linear_action]
      noncomm_ring
    rw [g_inverse_lipschitz, c1, c2, abs_le_one_cases, main_result_step_three]
    have z : int_to_complex_matrix (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : int_to_complex_matrix (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : int_to_complex_matrix (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have h_pow_ne_zero_3 : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [skew_hermitian_decomposition hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, main_hypothesis_2,
              ← conjTranspose_mul, main_hypothesis_2]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := skew_hermitian_decomposition hτ
    exact smul_right_injective _ h_pow_ne_zero_3 this
  have differentiability_of_matrix_determinant := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at differentiability_of_matrix_determinant
  have single_dot_prod : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have det_map_eq : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [single_dot_prod, det_map_eq] at differentiability_of_matrix_determinant
  apply Complex.ofReal_injective
  push_cast
  rw [← differentiability_of_matrix_determinant, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def symplectic_block_construction_gaussian_theta_transformations (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma block_construction_is_symplectic {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : symplectic_block_construction_gaussian_theta_transformations U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, symplectic_block_construction_gaussian_theta_transformations, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma block_construction_action_on_tau {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    fractional_linear_transformation (symplectic_block_construction_gaussian_theta_transformations U V S) τ = int_to_complex_matrix Uᵀ * τ * int_to_complex_matrix U + int_to_complex_matrix S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (int_to_complex_matrix V)⁻¹ = int_to_complex_matrix U := by
    apply Matrix.inv_eq_left_inv
    rw [← int_to_complex_matrix_mul, hUV]; ext i j; simp [one_apply]
  have hVU' : int_to_complex_matrix V * int_to_complex_matrix U = 1 := by
    rw [← int_to_complex_matrix_mul, hVU]; ext i j; simp [one_apply]
  have h0 : int_to_complex_matrix (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [fractional_linear_transformation, upper_block_linear_action, lower_block_linear_action, symplectic_block_construction_gaussian_theta_transformations,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (int_to_complex_matrix Uᵀ * τ + int_to_complex_matrix (S * V)) * (int_to_complex_matrix 0 * τ + int_to_complex_matrix V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, int_to_complex_matrix_mul, Matrix.mul_assoc (int_to_complex_matrix S),
    hVU', Matrix.mul_one]

private def diagonal_with_exception (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def elementary_symplectic_matrix (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (diagonal_with_exception k 0 1) (diagonal_with_exception k (-1) 0) (diagonal_with_exception k 1 0) (diagonal_with_exception k 0 1)

private lemma elementary_symplectic_is_symplectic (k : Fin g) :
    elementary_symplectic_matrix k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, elementary_symplectic_matrix, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [diagonal_with_exception, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma elementary_symplectic_det_at_zero (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (lower_block_linear_action (elementary_symplectic_matrix k) τ).det = τ k k := by
  have entry : ∀ i j, lower_block_linear_action (elementary_symplectic_matrix k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [lower_block_linear_action, elementary_symplectic_matrix, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, diagonal_with_exception]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma imaginary_part_congruence (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (int_to_complex_matrix Pᵀ * τ * int_to_complex_matrix P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma symplectic_max_imag_det_diagonal_lower_bound (h_intro_assumption_2 : symplectic_action_well_definedness) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((fractional_linear_transformation γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (hasFDeriv_re_of_hasDerivAt : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := elementary_symplectic_is_symplectic k
  obtain ⟨hunit, h_well_defined, -⟩ := h_intro_assumption_2 g _ hσ τ hτ
  have fiber_product_construction := det_imag_normsq_identity hσ hτ.1 hunit h_well_defined.1
  rw [elementary_symplectic_det_at_zero k hk] at fiber_product_construction
  have h1 := hmax _ hσ
  have hp1 : 0 < ((fractional_linear_transformation (elementary_symplectic_matrix k) τ).map Complex.im).det :=
    h_well_defined.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have has_deriv_re : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp hasFDeriv_re_of_hasDerivAt
    nlinarith
  nlinarith

theorem main_theorem_conjunction_assertion : main_theorem_conjunction_gaussian_theta_transformations := by
  intro h_intro_assumption_2 h_finite_order_id hMax g
  obtain ⟨countable_mv_polynomial, hcM, hM⟩ := h_finite_order_id g
  refine ⟨min countable_mv_polynomial (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, bdd_above_cond, hmax⟩ := hMax g τ hτ
  have h_height_bound_5 : symmetric_positive_definite_imag (fractional_linear_transformation γ₀ τ) := (h_intro_assumption_2 g γ₀ bdd_above_cond τ hτ).2.1
  obtain ⟨U, hU, h_image_membership⟩ := hM ((fractional_linear_transformation γ₀ τ).map Complex.im) h_height_bound_5.2
  simp only at h_image_membership
  obtain ⟨h_tau_eq, hoff, vec_dot_prop⟩ := h_image_membership
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := fractional_linear_transformation γ₀ τ with hτ₁
  set τ' := int_to_complex_matrix Uᵀ * τ₁ * int_to_complex_matrix U with hτ'
  have tau_symm : τ'ᵀ = τ' := by
    have e1 : (int_to_complex_matrix U)ᵀ = int_to_complex_matrix Uᵀ := by ext; simp
    have e2 : (int_to_complex_matrix Uᵀ)ᵀ = int_to_complex_matrix U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, h_height_bound_5.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with h_s_def_3
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun tau_symm i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have h_symplectic_5 := block_construction_is_symplectic hVU hS
  have hγ := mul_mem h_symplectic_5 bdd_above_cond
  refine ⟨_, hγ, ?_⟩
  have hcomp : fractional_linear_transformation (symplectic_block_construction_gaussian_theta_transformations U U⁻¹ S * γ₀) τ = τ' + int_to_complex_matrix S := by
    rw [(h_intro_assumption_2 g γ₀ bdd_above_cond τ hτ).2.2 _ h_symplectic_5, block_construction_action_on_tau hVU]
  set τ₂ := fractional_linear_transformation (symplectic_block_construction_gaussian_theta_transformations U U⁻¹ S * γ₀) τ with hτ₂
  have h_siegel_lemma : symmetric_positive_definite_imag τ₂ := (h_intro_assumption_2 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← imaginary_part_congruence U τ₁]
    ext i j
    simp [hτ']
  have differentiability_of_matrix_determinant : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have h_symplectic_group : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((fractional_linear_transformation γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (h_intro_assumption_2 g _ hγ τ hτ).2.2 γ' hγ', differentiability_of_matrix_determinant]
    exact hmax _ (mul_mem hγ' hγ)
  have hasFDeriv_re_of_hasDerivAt : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : int_to_complex_matrix S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at h_tau_eq hoff vec_dot_prop
  simp only [Matrix.map_apply] at h_tau_eq hoff
  have first_map_eq : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := symplectic_max_imag_det_diagonal_lower_bound h_intro_assumption_2 h_siegel_lemma h_symplectic_group ⟨0, i.pos⟩ hk (hasFDeriv_re_of_hasDerivAt _ _)
    exact this.trans (h_tau_eq _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [h_siegel_lemma.1.apply]
  have hc1 : min countable_mv_polynomial (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (first_map_eq i), fun i j => ?_, fun m => ?_, hasFDeriv_re_of_hasDerivAt⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := h_tau_eq i j h.le
        have h3 := first_map_eq i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [first_map_eq i]), min_self]
      · have h1 := hoff j i h
        have h2 := h_tau_eq j i h.le
        have h3 := first_map_eq j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [first_map_eq i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (vec_dot_prop m)

end bounded_height_framework.gaussian_theta_transformations
