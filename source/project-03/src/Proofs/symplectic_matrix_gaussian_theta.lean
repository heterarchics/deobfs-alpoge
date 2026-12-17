module
public import Proofs.gaussian_theta_transitivity

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

private lemma matrix_eq_of_col_vec_eq {X Y : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j, X *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1) : X = Y := by
  ext i j
  have := congrFun (h j) i
  simpa [mulVec_single_one] using this

private lemma int_matrix_eq_of_cast_eq {X Y : Matrix (Fin g) (Fin g) ℤ}
    (h : X.map (Int.cast : ℤ → ℂ) = Y.map Int.cast) : X = Y :=
  Matrix.map_injective Int.cast_injective h

private lemma int_matrix_map_mul_gaussian_theta_transformations (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private lemma int_matrix_map_sub (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X - Y).map (Int.cast : ℤ → ℂ) = X.map Int.cast - Y.map Int.cast := by
  ext; simp

private lemma int_matrix_map_one_gaussian_theta_transformations : (1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

private lemma symplectic_block_decomposition_gaussian_theta_transformations_2 (τ τ' R B : Matrix (Fin g) (Fin g) ℂ)
    (P Q S T : Matrix (Fin g) (Fin g) ℤ) (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hB : B.IsSymm)
    (hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)))
    (h_matrix_action : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ))
    (h_final_bound_2 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = numerator_block (fromBlocks T (-Q) (-S) P) τ := by
  set exponential_nilpotent := P.map (Int.cast : ℤ → ℂ) with hPc
  set diophantine_condition := Q.map (Int.cast : ℤ → ℂ) with one_minus_eps_commutes_with_ad
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set theta_shifted_by_characteristic := T.map (Int.cast : ℤ → ℂ) with h_continuous_4
  have option_equiv_eq : Rᵀ = Scᵀ * τ' + theta_shifted_by_characteristicᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : theta_shifted_by_characteristicᵀ * Sc = Scᵀ * theta_shifted_by_characteristic := by
    rw [option_equiv_eq, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (exponential_nilpotent - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h_matrix_action
    rw [mul_sub, ← Matrix.mul_assoc, h_matrix_action, sub_sub_cancel]
  have h3 : τ' * (exponential_nilpotent - Sc * τ) = theta_shifted_by_characteristic * τ - diophantine_condition := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq h_final_bound_2.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : theta_shifted_by_characteristicᵀ * exponential_nilpotent - Scᵀ * diophantine_condition = 1 := by
    calc theta_shifted_by_characteristicᵀ * exponential_nilpotent - Scᵀ * diophantine_condition = Scᵀ * (theta_shifted_by_characteristic * τ - diophantine_condition) + theta_shifted_by_characteristicᵀ * (exponential_nilpotent - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc theta_shifted_by_characteristicᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (exponential_nilpotent - Sc * τ) := by rw [← h3, option_equiv_eq, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h_a4_ne_zero : exponential_nilpotentᵀ * theta_shifted_by_characteristic - diophantine_conditionᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (exponential_nilpotent - Sc * τ)ᵀ * (theta_shifted_by_characteristic * τ - diophantine_condition) = (theta_shifted_by_characteristic * τ - diophantine_condition)ᵀ * (exponential_nilpotent - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have exp_nilpotent_intertiner : (exponential_nilpotent - Sc * τ)ᵀ * (theta_shifted_by_characteristic * τ - diophantine_condition) - (theta_shifted_by_characteristic * τ - diophantine_condition)ᵀ * (exponential_nilpotent - Sc * τ) =
      (diophantine_conditionᵀ * exponential_nilpotent - exponential_nilpotentᵀ * diophantine_condition) + (exponential_nilpotentᵀ * theta_shifted_by_characteristic - diophantine_conditionᵀ * Sc - 1) * τ - τ * (theta_shifted_by_characteristicᵀ * exponential_nilpotent - Scᵀ * diophantine_condition - 1) -
        τ * (Scᵀ * theta_shifted_by_characteristic - theta_shifted_by_characteristicᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h_a4_ne_zero, h1] at exp_nilpotent_intertiner
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at exp_nilpotent_intertiner
  rw [eq_comm, sub_eq_zero] at exp_nilpotent_intertiner
  have derivation_pair_in_closure : Tᵀ * S = Sᵀ * T := int_matrix_eq_of_cast_eq (by
    rw [int_matrix_map_mul_gaussian_theta_transformations, int_matrix_map_mul_gaussian_theta_transformations, transpose_map, transpose_map]; exact h1)
  have four_vector_interleave : Tᵀ * P - Sᵀ * Q = 1 := int_matrix_eq_of_cast_eq (by
    rw [int_matrix_map_sub, int_matrix_map_mul_gaussian_theta_transformations, int_matrix_map_mul_gaussian_theta_transformations, transpose_map, transpose_map, int_matrix_map_one_gaussian_theta_transformations]; exact h4)
  have convexity_bound_2 : Qᵀ * P = Pᵀ * Q := int_matrix_eq_of_cast_eq (by
    rw [int_matrix_map_mul_gaussian_theta_transformations, int_matrix_map_mul_gaussian_theta_transformations, transpose_map, transpose_map]; exact exp_nilpotent_intertiner)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transpose_neg, derivation_pair_in_closure]
  · simp [transpose_neg, convexity_bound_2]
  · simpa [transpose_neg] using four_vector_interleave
  · have hXR : (exponential_nilpotent - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [numerator_block, denominator_block, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← one_minus_eps_commutes_with_ad, ← h_continuous_4, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma int_vec_add_cast (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma int_vec_smul_cast (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma int_to_complex_subtraction (p r : Fin g → ℤ) :
    (fun j => (((p - r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) - fun j => (r j : ℂ) := by
  ext; simp

private lemma int_single_cast_eq_single (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma int_zero_vec_cast_eq_zero : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma pairing_zero_at_origin (τ : Matrix (Fin g) (Fin g) ℂ) : shift_vector τ 0 0 = 0 := by
  rw [shift_vector, int_zero_vec_cast_eq_zero, mulVec_zero, add_zero]

private lemma additivity_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    shift_vector τ (p + r) (q + s) = shift_vector τ p q + shift_vector τ r s := by
  simp only [shift_vector, int_vec_add_cast, mulVec_add]
  abel

private lemma pairing_subtraction_identity (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    shift_vector τ (p - r) (q - s) = shift_vector τ p q - shift_vector τ r s := by
  simp only [shift_vector, int_to_complex_subtraction, mulVec_sub]
  abel

private lemma homogeneity_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    shift_vector τ (k • p) (k • q) = (k : ℂ) • shift_vector τ p q := by
  simp only [shift_vector, int_vec_smul_cast, mulVec_smul, smul_add]

private lemma lattice_scaling_from_affine_condition {N M : ℕ} (hM : 0 < M) (τ τ' R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ)
    (bound_helper : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ combined_index_map τ M p q + b = combined_index_map τ' M p q + (N : ℂ) • shift_vector τ' p' q')
    (p q : Fin g → ℤ) : ∃ p'' q'' : Fin g → ℤ, R *ᵥ shift_vector τ p q =
      shift_vector τ' (p + ((M : ℤ) * N) • p'') (q + ((M : ℤ) * N) • q'') := by
  obtain ⟨p0, q0, h0⟩ := bound_helper 0 0
  have hb : b = (N : ℂ) • shift_vector τ' p0 q0 := by
    rwa [combined_index_map, combined_index_map, pairing_zero_at_origin, pairing_zero_at_origin, smul_zero, mulVec_zero,
      zero_add, zero_add] at h0
  obtain ⟨p', q', h⟩ := bound_helper p q
  refine ⟨p' - p0, q' - q0, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [combined_index_map, mulVec_smul, hb] at h
  have h' : (M : ℂ)⁻¹ • (R *ᵥ shift_vector τ p q) = (M : ℂ)⁻¹ • shift_vector τ' p q +
      (N : ℂ) • (shift_vector τ' p' q' - shift_vector τ' p0 q0) := by
    rw [eq_sub_of_add_eq h, smul_sub]
    abel
  have h'' := congrArg (fun v => (M : ℂ) • v) h'
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hM', one_smul] at h''
  rw [h'', additivity_gaussian_theta_transformations, homogeneity_gaussian_theta_transformations, pairing_subtraction_identity]
  push_cast
  rfl

private def transpose_matrix_of (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma transpose_matrix_col_action (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (transpose_matrix_of v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [transpose_matrix_of]

private lemma symplectic_matrix_existence {N M : ℕ} (hM : 0 < M)
    (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ)
    (bound_helper : ∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ combined_index_map τ M p q + b = combined_index_map τ' M p q + (N : ℂ) • shift_vector τ' p' q') :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, congruent_identity_mod_n (M * N) (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose partial_sum_mul_element scale_integer_matrix hf using lattice_scaling_from_affine_condition hM τ τ' R b bound_helper
  set k : ℤ := (M : ℤ) * N with hk
  refine ⟨transpose_matrix_of fun j => Pi.single j 1 + k • partial_sum_mul_element (Pi.single j 1) 0,
    transpose_matrix_of fun j => 0 + k • scale_integer_matrix (Pi.single j 1) 0,
    transpose_matrix_of fun j => 0 + k • partial_sum_mul_element 0 (Pi.single j 1),
    transpose_matrix_of fun j => Pi.single j 1 + k • scale_integer_matrix 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · have hdvd : ((M * N : ℕ) : ℤ) = k := by rw [hk]; push_cast; rfl
    intro i j
    rw [hdvd]
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, transpose_matrix_of, Pi.single_apply,     one_apply, fromBlocks, Matrix.sub_apply]
  · refine matrix_eq_of_col_vec_eq fun j => ?_
    rw [← mulVec_mulVec, add_mulVec, ← mulVec_mulVec, transpose_matrix_col_action,
      transpose_matrix_col_action]
    have := hf (Pi.single j 1) 0
    unfold shift_vector at this
    rw [int_single_cast_eq_single, int_zero_vec_cast_eq_zero, add_zero] at this
    exact this
  · refine matrix_eq_of_col_vec_eq fun j => ?_
    rw [add_mulVec, ← mulVec_mulVec, transpose_matrix_col_action, transpose_matrix_col_action]
    have := hf 0 (Pi.single j 1)
    unfold shift_vector at this
    rw [int_single_cast_eq_single, int_zero_vec_cast_eq_zero, mulVec_zero, zero_add] at this
    exact this

private lemma matrix_mulVec_single_eq_col (X : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (X i j : ℂ) := by
  ext i; simp

private lemma theta_shift_by_lattice_gaussian_theta_transformations_2 (hq : theta_quasi_periodicity_gaussian_theta_transformations_3) {N : ℕ} (hN : N ≠ 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : derivation_rank_kernel_structure g N) :
    theta_series_with_shift_gaussian_theta_transformations_3 N τ (z + (N : ℂ) • shift_vector τ p q) c =
      exp (-(Real.pi * I * ((N : ℂ) ^ 2 * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ)))) -
        2 * Real.pi * I * ((N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * theta_series_with_shift_gaussian_theta_transformations_3 N τ z c := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h := hq g N τ z ((N : ℤ) • p) ((N : ℤ) • q) c hτ
  rw [homogeneity_gaussian_theta_transformations, Int.cast_natCast, int_vec_smul_cast, int_vec_smul_cast, Int.cast_natCast] at h
  rw [h]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  have cross_product_proportionality : ((N : ℂ) • fun j => (p j : ℂ)) ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (N : ℂ) * ((fun j => (p j : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have graded_eigenvector_fixed : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ ((N : ℂ) • fun j => (q j : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [cross_product_proportionality, graded_eigenvector_fixed, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

private lemma exp_affine_const_implies_a_zero {a C : ℂ} (h : ∀ t : ℂ, exp (t * a + C) = 1) : a = 0 := by
  by_contra ha
  have h0 := h 0
  have h1 := h (Real.pi * I / a)
  rw [zero_mul, zero_add] at h0
  rw [exp_add, h0, mul_one, div_mul_cancel₀ _ ha, exp_pi_mul_I] at h1
  norm_num at h1

private lemma theta_transformation_linear_relation (hq : theta_quasi_periodicity_gaussian_theta_transformations_3) (hnz : theta_nonvanishing_gaussian_theta_transformations_5) {N : ℕ}
    (hN : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : symmetric_positive_definite_imag τ) (hτ' : symmetric_positive_definite_imag τ')
    (hF : ∀ z, theta_function_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • theta_function_gaussian_theta_transformations_3 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ shift_vector τ p q = shift_vector τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ shift_vector τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have valuation_bound_submodule_2 : N ≠ 0 := hN.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast valuation_bound_submodule_2
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set p_vals : Fin g → ℂ := fun j => (p' j : ℂ) with p_prime_complex_def
  set lam : Fin g → ℂ := (N : ℂ) • shift_vector τ p q with is_homogeneous_3
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (p_vals ⬝ᵥ τ' *ᵥ p_vals))) - 2 * Real.pi * I * ((N : ℂ) * (p_vals ⬝ᵥ w))
  have mixed_sub : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z hN hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have radius_bound_2 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • shift_vector τ' p' q' := by
      rw [mulVec_add, is_homogeneous_3, mulVec_smul, hl]
      abel
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [radius_bound_2, theta_shift_by_lattice_gaussian_theta_transformations_2 hq valuation_bound_submodule_2 τ' hτ'.1, e2, is_homogeneous_3, theta_shift_by_lattice_gaussian_theta_transformations_2 hq valuation_bound_submodule_2 τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', is_homogeneous_3, hpc, p_prime_complex_def]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have second_order_expansion_identity_derivation_extension : ∀ (v : Fin g → ℂ) (t : ℂ),
      F (t • v + lam) + E (t • v) - (E' (R *ᵥ (t • v) + b) + F (t • v)) =
        t * (v ⬝ᵥ A *ᵥ lam + lam ⬝ᵥ A *ᵥ v - 2 * Real.pi * I * N * (pc ⬝ᵥ v) +
          2 * Real.pi * I * N * (p_vals ⬝ᵥ R *ᵥ v)) +
        (F lam + E 0 - (E' (R *ᵥ 0 + b) + F 0)) := by
    intro v t
    simp only [F, E, E', mulVec_add, mulVec_smul, mulVec_zero, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_add]
    ring
  have hW : ∀ v : Fin g → ℂ, v ⬝ᵥ ((A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ p_vals)) = 0 := by
    intro v
    have h := exp_affine_const_implies_a_zero fun t => by rw [← second_order_expansion_identity_derivation_extension v t]; exact mixed_sub (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (p_vals ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have h_w_nonneg : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ p_vals) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [is_homogeneous_3, mulVec_smul] at h_w_nonneg
  rw [smul_mulVec]
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  funext j
  have h := congrFun h_w_nonneg j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  have hX : ((A + Aᵀ) *ᵥ shift_vector τ p q) j =
      2 * Real.pi * I * (pc j - (Rᵀ *ᵥ p_vals) j) := by
    apply mul_left_cancel₀ hN'
    linear_combination h
  rw [hX]
  field_simp

theorem theta_equivalence_implies_symplectic : main_theorem_3_gaussian_theta_transformations := by
  intro hq hnz hfac g M τ τ' R b hM _ hτ hτ' log_height_div bound_helper
  obtain ⟨A, l, c0, hF⟩ := hfac g τ τ' R b hτ hτ' log_height_div
  obtain ⟨P, Q, S, T, hcong, h_final_bound_2, hR⟩ := symplectic_matrix_existence hM τ τ' R b bound_helper
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (A + Aᵀ) with b_def
  have h_is_symm : B.IsSymm := by
    rw [IsSymm, b_def, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have h_linear_map_3 := theta_transformation_linear_relation hq hnz two_pos (dvd_refl 2) hτ hτ' hF
  have h_quotient_proj_single : ∀ j, shift_vector τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [shift_vector, int_single_cast_eq_single, int_zero_vec_cast_eq_zero, add_zero]
  have h_quotient_single : ∀ j, shift_vector τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [shift_vector, int_single_cast_eq_single, int_zero_vec_cast_eq_zero, mulVec_zero, zero_add]
  have h_matrix_action : B * τ = 1 - Rᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_eq_of_col_vec_eq fun j => ?_
    have h := h_linear_map_3 (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_quotient_proj_single, mulVec_mulVec, h_final_bound_2, add_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col,
        matrix_mulVec_single_eq_col]
      rfl)
    rw [h_quotient_proj_single, mulVec_mulVec, int_single_cast_eq_single] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col]
  have hBS : B = -(Rᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_eq_of_col_vec_eq fun j => ?_
    have h := h_linear_map_3 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_quotient_single, hR, add_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col, matrix_mulVec_single_eq_col]
      rfl)
    rw [h_quotient_single, int_zero_vec_cast_eq_zero, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col]
  obtain ⟨h_action, hact⟩ :=
    symplectic_block_decomposition_gaussian_theta_transformations_2 τ τ' R B P Q S T hτ.1 hτ'.1 h_is_symm hBS h_matrix_action h_final_bound_2 hR
  exact ⟨_, h_action, hcong, hact⟩

end bounded_height_framework.gaussian_theta_transformations


