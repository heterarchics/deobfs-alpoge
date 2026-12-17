module
public import Proofs.theta_series_shift
public import Proofs.symplectic_block_identities_2
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma exp_product_rearrangement {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev int_matrix_to_complex_gaussian_theta_transformations_3 (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma cast_commutes_with_matvec (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 (A *ᵥ n) = int_matrix_to_complex_gaussian_theta_transformations_3 A *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n := by
  ext j
  simp [int_to_complex_embedding_gaussian_theta_transformations_2, mulVec, dotProduct]

private lemma cast_neg_vec (n : Fin g → ℤ) : int_to_complex_embedding_gaussian_theta_transformations_2 (-n) = -int_to_complex_embedding_gaussian_theta_transformations_2 n := by
  ext j
  simp [int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma dot_product_adjoint (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem theta_shift_by_integer_vector {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = int_matrix_to_complex_gaussian_theta_transformations_3 A - τ' * int_matrix_to_complex_gaussian_theta_transformations_3 C) (hN : ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (C *ᵥ n)) -
        Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 A) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_series_sum_gaussian_theta_transformations_2 τ' a b (P *ᵥ (z + int_to_complex_embedding_gaussian_theta_transformations_2 n)) *
        exp (-(Real.pi * I * ((z + int_to_complex_embedding_gaussian_theta_transformations_2 n) ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P) *ᵥ (z + int_to_complex_embedding_gaussian_theta_transformations_2 n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) *
        (theta_series_sum_gaussian_theta_transformations_2 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P) *ᵥ z)))) := by
  set N := (int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P with card_def_2
  set fin_function_fin_equiv_combinatorics := int_to_complex_embedding_gaussian_theta_transformations_2 n
  have hsplit : P *ᵥ (z + fin_function_fin_equiv_combinatorics) = P *ᵥ z + τ' *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ n)) + int_to_complex_embedding_gaussian_theta_transformations_2 (A *ᵥ n) := by
    rw [cast_neg_vec, cast_commutes_with_matvec, cast_commutes_with_matvec, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, theta_z_integer_shift, theta_tau_integer_shift hτ', ← ha n]
  have f1 : int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ n)) =
      fin_function_fin_equiv_combinatorics ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 A) *ᵥ fin_function_fin_equiv_combinatorics - fin_function_fin_equiv_combinatorics ⬝ᵥ N *ᵥ fin_function_fin_equiv_combinatorics := by
    rw [cast_neg_vec, cast_commutes_with_matvec, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      dot_product_adjoint, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * int_matrix_to_complex_gaussian_theta_transformations_3 C = int_matrix_to_complex_gaussian_theta_transformations_3 A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : int_to_complex_embedding_gaussian_theta_transformations_2 (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(fin_function_fin_equiv_combinatorics ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (C *ᵥ n) := by
    rw [cast_neg_vec, neg_dotProduct, dotProduct_add, card_def_2, ← mulVec_mulVec,
      ← dot_product_adjoint, dotProduct_comm (int_to_complex_embedding_gaussian_theta_transformations_2 (C *ᵥ n)) b, cast_commutes_with_matvec]
    ring
  have pair_four_eq_and : (z + fin_function_fin_equiv_combinatorics) ⬝ᵥ N *ᵥ (z + fin_function_fin_equiv_combinatorics) = z ⬝ᵥ N *ᵥ z + 2 * (fin_function_fin_equiv_combinatorics ⬝ᵥ N *ᵥ z) + fin_function_fin_equiv_combinatorics ⬝ᵥ N *ᵥ fin_function_fin_equiv_combinatorics := by
    have := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hN z fin_function_fin_equiv_combinatorics
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine exp_product_rearrangement ?_
  rw [f1, f2, pair_four_eq_and]
  ring

private theorem theta_shift_by_symplectic_image {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * int_matrix_to_complex_gaussian_theta_transformations_3 D - int_matrix_to_complex_gaussian_theta_transformations_3 B)
    (hQ : ((int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ + τ * (int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ) * P = 1)
    (hN : ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m)) -
        Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 B) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_series_sum_gaussian_theta_transformations_2 τ' a b (P *ᵥ (z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P) *ᵥ
          (z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)))) =
      exp (-(Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) -
          2 * Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ (z + β))) *
        (theta_series_sum_gaussian_theta_transformations_2 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P) *ᵥ z)))) := by
  set N := (int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * P with card_def_2
  set mv := int_to_complex_embedding_gaussian_theta_transformations_2 m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m) + int_to_complex_embedding_gaussian_theta_transformations_2 (-(B *ᵥ m)) := by
    rw [cast_neg_vec, cast_commutes_with_matvec, cast_commutes_with_matvec, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, theta_z_integer_shift, theta_tau_integer_shift hτ']
  have hb' := hb m
  have hQ' : (int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * P + τ * (N) = 1 := by
    rw [card_def_2, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have tale_specialization_property : int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m) ⬝ᵥ τ' *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 B) *ᵥ mv := by
    rw [cast_commutes_with_matvec, dot_product_adjoint, dot_product_adjoint, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * τ' * int_matrix_to_complex_gaussian_theta_transformations_3 D + τ * N * τ =
        τ + (int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 B := by
      rw [Matrix.mul_assoc _ τ', show τ' * int_matrix_to_complex_gaussian_theta_transformations_3 D = P * τ + int_matrix_to_complex_gaussian_theta_transformations_3 B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [cast_commutes_with_matvec, dot_product_adjoint, dot_product_adjoint, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have pair_four_eq_and : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine exp_product_rearrangement ?_
  rw [pair_four_eq_and, dotProduct_add, dotProduct_comm (int_to_complex_embedding_gaussian_theta_transformations_2 (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * tale_specialization_property - 2 * ↑Real.pi * I * g2

private lemma symplectic_block_identities_gaussian_theta_transformations_5 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (int_matrix_to_complex_gaussian_theta_transformations_3 A)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 C = (int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 A ∧
      (int_matrix_to_complex_gaussian_theta_transformations_3 B)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 D = (int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 B ∧
      (int_matrix_to_complex_gaussian_theta_transformations_3 A)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 D - (int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 B = 1 ∧
      int_matrix_to_complex_gaussian_theta_transformations_3 C * (int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ = int_matrix_to_complex_gaussian_theta_transformations_3 D * (int_matrix_to_complex_gaussian_theta_transformations_3 C)ᵀ ∧
      (int_matrix_to_complex_gaussian_theta_transformations_3 D)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 A - (int_matrix_to_complex_gaussian_theta_transformations_3 B)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 h
  have h₆ := symplectic_transpose_identity h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → int_matrix_to_complex_gaussian_theta_transformations_3 X = int_matrix_to_complex_gaussian_theta_transformations_3 Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      int_matrix_to_complex_gaussian_theta_transformations_3 (X * Y) = int_matrix_to_complex_gaussian_theta_transformations_3 X * int_matrix_to_complex_gaussian_theta_transformations_3 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      int_matrix_to_complex_gaussian_theta_transformations_3 (X - Y) = int_matrix_to_complex_gaussian_theta_transformations_3 X - int_matrix_to_complex_gaussian_theta_transformations_3 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have house_one_le_one_house_function_and_theta_polynomials : int_matrix_to_complex_gaussian_theta_transformations_3 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have pred_trace : ∀ X : Matrix (Fin g) (Fin g) ℤ, int_matrix_to_complex_gaussian_theta_transformations_3 Xᵀ = (int_matrix_to_complex_gaussian_theta_transformations_3 X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, pred_trace, pred_trace] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, pred_trace, pred_trace] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, pred_trace, pred_trace, house_one_le_one_house_function_and_theta_polynomials] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, pred_trace, pred_trace] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, pred_trace, pred_trace, house_one_le_one_house_function_and_theta_polynomials] at this

theorem symplectic_action_on_period_matrix (hact : symplectic_action_well_definedness)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symmetric_positive_definite_complex_matrix (fractional_linear_transformation γ τ) ∧ IsUnit ((lower_block_linear_action γ τ)⁻¹ᵀ).det ∧
      (lower_block_linear_action γ τ)⁻¹ᵀ =
        int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₁ - fractional_linear_transformation γ τ * int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁ ∧
      (lower_block_linear_action γ τ)⁻¹ᵀ * τ =
        fractional_linear_transformation γ τ * int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₂ - int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₂ ∧
      ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₂)ᵀ + τ * (int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁)ᵀ) *
        (lower_block_linear_action γ τ)⁻¹ᵀ = 1 ∧
      ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁)ᵀ * (lower_block_linear_action γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨det_bound_divisibility, h_well_defined, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    symplectic_block_identities_gaussian_theta_transformations_5 (symplectic_from_blocks hγ)
  set scalar_multiples_set := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₁
  set centralizer_extension := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₂
  set integral_valuation_lift := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁
  set Dc := int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₂
  set Q := lower_block_linear_action γ τ with q_zero_eq
  set τ' := fractional_linear_transformation γ τ with def_tau_prime
  have h_transpose_mul_inv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q det_bound_divisibility
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q det_bound_divisibility
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, h_transpose_mul_inv, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have h_matrix_eq_5 : Qᵀ = Dcᵀ + τ * integral_valuation_liftᵀ := by
    rw [q_zero_eq, lower_block_linear_action, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have h_transfer_identity : Qᵀ * τ' = τ * scalar_multiples_setᵀ + centralizer_extensionᵀ := by
    conv_lhs => rw [← h_well_defined.1.eq]
    rw [def_tau_prime, fractional_linear_transformation, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      upper_block_linear_action, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨h_well_defined, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q det_bound_divisibility)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_transfer_identity, h_matrix_eq_5]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h_transfer_identity, h_matrix_eq_5]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← h_matrix_eq_5, hQP]
  · have hC : Q * integral_valuation_liftᵀ = integral_valuation_lift * Qᵀ := by
      rw [h_matrix_eq_5, q_zero_eq, lower_block_linear_action, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : integral_valuation_liftᵀ * Q⁻¹ᵀ = Q⁻¹ * integral_valuation_lift := by
      calc integral_valuation_liftᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * integral_valuation_liftᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * integral_valuation_lift := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma half_cast_dot_product (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, int_to_complex_embedding_gaussian_theta_transformations_2, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma vec_to_complex_dot_product (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ int_matrix_to_complex_gaussian_theta_transformations_3 S *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← cast_commutes_with_matvec]
  simp [dotProduct, int_to_complex_embedding_gaussian_theta_transformations_2]

private lemma mat_to_complex_mul_compatible (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (int_matrix_to_complex_gaussian_theta_transformations_3 X)ᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 Y = int_matrix_to_complex_gaussian_theta_transformations_3 (Xᵀ * Y) := by
  rw [show int_matrix_to_complex_gaussian_theta_transformations_3 (Xᵀ * Y) = int_matrix_to_complex_gaussian_theta_transformations_3 Xᵀ * int_matrix_to_complex_gaussian_theta_transformations_3 Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma exp_two_pi_i_integer_eq_one (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma theta_transformation_identity_gaussian_theta_transformations {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 n ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁)ᵀ *
          int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₁) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 n)) := by
  have hb := symplectic_from_blocks hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 hb
  obtain ⟨k, hk⟩ := symplectic_diagonal_parity_A hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := symmetric_quadratic_form_parity hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, half_cast_dot_product,
    half_cast_dot_product, mat_to_complex_mul_compatible,
    vec_to_complex_dot_product]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_two_pi_i_integer_eq_one j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma theta_dual_transformation_identity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          int_to_complex_embedding_gaussian_theta_transformations_2 (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          int_to_complex_embedding_gaussian_theta_transformations_2 (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₂)ᵀ *
          int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₁₂) *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m))) := by
  have hb := symplectic_from_blocks hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := symplectic_block_identities_gaussian_theta_transformations_3 hb
  obtain ⟨k, hk⟩ := symplectic_diagonal_parity_B hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := symmetric_quadratic_form_parity hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have transfer_prop_a := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at transfer_prop_a
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at transfer_prop_a
    linear_combination (-1 : ℤ) * transfer_prop_a
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, half_cast_dot_product,
    half_cast_dot_product, mat_to_complex_mul_compatible,
    vec_to_complex_dot_product]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← exp_two_pi_i_integer_eq_one j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem theta_functional_equation_gaussian_theta_transformations_3 (hact : symplectic_action_well_definedness) (h_deformation : theta_span_submodule)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁)ᵀ *
          (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z := by
  obtain ⟨h_well_defined, -, hP₁, hP₂, hQ, hN⟩ := symplectic_action_on_period_matrix hact hγ hτ
  refine theta_uniqueness h_deformation hτ 0 0 ?_
    (fun n z => theta_shift_by_integer_vector h_well_defined.1 hP₁ hN _ _ 0
      (theta_transformation_identity_gaussian_theta_transformations hγ) n z)
    (fun m z => theta_shift_by_symplectic_image hτ.1 h_well_defined.1 hP₂ hQ hN _ _ 0
      (theta_dual_transformation_identity hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁)ᵀ *
      (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (theta_rational_linear_composition_differentiable 2 two_pos h_well_defined _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem theta_functional_equation_nonzero (hact : symplectic_action_well_definedness)
    (h_deformation : theta_span_submodule) (hnz : nonvanishing_of_period_matrix_gaussian_theta_transformations_2)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      theta_series_sum_gaussian_theta_transformations_2 (fractional_linear_transformation γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((lower_block_linear_action γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((int_matrix_to_complex_gaussian_theta_transformations_3 γ.toBlocks₂₁)ᵀ *
          (lower_block_linear_action γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * theta_series_sum_gaussian_theta_transformations_2 τ 0 0 z := by
  obtain ⟨s, hs⟩ := theta_functional_equation_gaussian_theta_transformations_3 hact h_deformation hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨h_well_defined, surj_witness, -⟩ := symplectic_action_on_period_matrix hact hγ hτ
  set P := (lower_block_linear_action γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ h_well_defined
    (residue_map_dual_number_valuation 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      residue_map_dual_number_valuation 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 surj_witness)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, theta_rational_characteristic 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end bounded_height_framework_2.gaussian_theta_transformations
