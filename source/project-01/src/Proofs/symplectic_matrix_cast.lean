module
public import Proofs.gaussian_theta_transitivity
import Proofs.gaussian_theta_transformations_11
import Proofs.log_kappa_lattice_periodicity
import Proofs.gaussian_summability_theta
import Proofs.theta_quasi_periodicity
import Proofs.symplectic_fixed_point_torsion
import Proofs.scalar_matrix_congruence
import Proofs.gaussian_theta_action
import Proofs.symplectic_period_matrix
import Proofs.symplectic_spinning_action

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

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
    (h_final_bound_4 : R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ))
    (hR : R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ)) :
    fromBlocks T (-Q) (-S) P ∈ symplecticGroup (Fin g) ℤ ∧
      τ' = numerator_block (fromBlocks T (-Q) (-S) P) τ ∧
      Rᵀ * (P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ) = 1 := by
  set domain_conditions := P.map (Int.cast : ℤ → ℂ) with hPc
  set packed_recurrence := Q.map (Int.cast : ℤ → ℂ) with one_minus_eps_commutes_with_ad
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  set theta_shifted_by_characteristic := T.map (Int.cast : ℤ → ℂ) with h_continuous_6
  have option_equiv_eq : Rᵀ = Scᵀ * τ' + theta_shifted_by_characteristicᵀ := by rw [hR, transpose_add, transpose_mul, hτ'.eq]
  have e1 : Rᵀ * Sc = Scᵀ * R := by
    have h := congrArg transpose hBS
    rw [hB.eq, transpose_neg, transpose_mul, transpose_transpose, hBS] at h
    exact neg_inj.mp h
  have h1 : theta_shifted_by_characteristicᵀ * Sc = Scᵀ * theta_shifted_by_characteristic := by
    rw [option_equiv_eq, hR, add_mul, mul_add, Matrix.mul_assoc] at e1
    exact add_left_cancel e1
  have h2 : Rᵀ * (domain_conditions - Sc * τ) = 1 := by
    rw [hBS, neg_mul, neg_eq_iff_eq_neg, neg_sub] at h_matrix_action
    rw [mul_sub, ← Matrix.mul_assoc, h_matrix_action, sub_sub_cancel]
  have h3 : τ' * (domain_conditions - Sc * τ) = theta_shifted_by_characteristic * τ - packed_recurrence := by
    rw [mul_sub, ← Matrix.mul_assoc, eq_sub_of_add_eq h_final_bound_4.symm, eq_sub_of_add_eq hR.symm, sub_mul]
    abel
  have h4 : theta_shifted_by_characteristicᵀ * domain_conditions - Scᵀ * packed_recurrence = 1 := by
    calc theta_shifted_by_characteristicᵀ * domain_conditions - Scᵀ * packed_recurrence = Scᵀ * (theta_shifted_by_characteristic * τ - packed_recurrence) + theta_shifted_by_characteristicᵀ * (domain_conditions - Sc * τ) := by
          rw [mul_sub, mul_sub, ← Matrix.mul_assoc theta_shifted_by_characteristicᵀ Sc τ, h1, ← Matrix.mul_assoc]
          abel
      _ = Rᵀ * (domain_conditions - Sc * τ) := by rw [← h3, option_equiv_eq, add_mul, Matrix.mul_assoc]
      _ = 1 := h2
  have h_a4_ne_zero : domain_conditionsᵀ * theta_shifted_by_characteristic - packed_recurrenceᵀ * Sc = 1 := by
    have := congrArg transpose h4
    rwa [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_one] at this
  have hsym : (domain_conditions - Sc * τ)ᵀ * (theta_shifted_by_characteristic * τ - packed_recurrence) = (theta_shifted_by_characteristic * τ - packed_recurrence)ᵀ * (domain_conditions - Sc * τ) := by
    rw [← h3, transpose_mul, hτ'.eq, Matrix.mul_assoc]
  have exp_nilpotent_intertiner : (domain_conditions - Sc * τ)ᵀ * (theta_shifted_by_characteristic * τ - packed_recurrence) - (theta_shifted_by_characteristic * τ - packed_recurrence)ᵀ * (domain_conditions - Sc * τ) =
      (packed_recurrenceᵀ * domain_conditions - domain_conditionsᵀ * packed_recurrence) + (domain_conditionsᵀ * theta_shifted_by_characteristic - packed_recurrenceᵀ * Sc - 1) * τ - τ * (theta_shifted_by_characteristicᵀ * domain_conditions - Scᵀ * packed_recurrence - 1) -
        τ * (Scᵀ * theta_shifted_by_characteristic - theta_shifted_by_characteristicᵀ * Sc) * τ := by
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, hτ.eq]
    noncomm_ring
  rw [hsym, h4, h_a4_ne_zero, h1] at exp_nilpotent_intertiner
  simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero] at exp_nilpotent_intertiner
  rw [eq_comm, sub_eq_zero] at exp_nilpotent_intertiner
  have term_one_x : Tᵀ * S = Sᵀ * T := int_matrix_eq_of_cast_eq (by
    rw [int_matrix_map_mul_gaussian_theta_transformations, int_matrix_map_mul_gaussian_theta_transformations, transpose_map, transpose_map]; exact h1)
  have four_vector_interleave : Tᵀ * P - Sᵀ * Q = 1 := int_matrix_eq_of_cast_eq (by
    rw [int_matrix_map_sub, int_matrix_map_mul_gaussian_theta_transformations, int_matrix_map_mul_gaussian_theta_transformations, transpose_map, transpose_map, int_matrix_map_one_gaussian_theta_transformations]; exact h4)
  have convexity_bound_2 : Qᵀ * P = Pᵀ * Q := int_matrix_eq_of_cast_eq (by
    rw [int_matrix_map_mul_gaussian_theta_transformations, int_matrix_map_mul_gaussian_theta_transformations, transpose_map, transpose_map]; exact exp_nilpotent_intertiner)
  refine ⟨SymplecticGroup.fromBlocks_mem_iff.2 ⟨?_, ?_, ?_⟩, ?_, h2⟩
  · simp [transpose_neg, term_one_x]
  · simp [transpose_neg, convexity_bound_2]
  · simpa [transpose_neg] using four_vector_interleave
  · have hXR : (domain_conditions - Sc * τ) * Rᵀ = 1 := mul_eq_one_comm.mp h2
    simp only [numerator_block, denominator_block, fromBlocks_map, toBlocks_fromBlocks₁₁,
      toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
      intro X; ext; simp
    rw [hn, hn, neg_mul, neg_add_eq_sub, ← hPc, ← hSc, ← one_minus_eps_commutes_with_ad, ← h_continuous_6, ← sub_eq_add_neg,
      inv_eq_right_inv hXR, ← h3, Matrix.mul_assoc, hXR, mul_one]

private lemma int_vec_add_cast (p r : Fin g → ℤ) :
    (fun j => (((p + r) j : ℤ) : ℂ)) = (fun j => (p j : ℂ)) + fun j => (r j : ℂ) := by
  ext; simp

private lemma int_vec_smul_cast (k : ℤ) (p : Fin g → ℤ) :
    (fun j => (((k • p) j : ℤ) : ℂ)) = (k : ℂ) • fun j => (p j : ℂ) := by
  ext; simp

private lemma int_single_cast_eq_single (j : Fin g) :
    (fun i => (((Pi.single j (1 : ℤ) : Fin g → ℤ) i : ℤ) : ℂ)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

private lemma int_zero_vec_cast_eq_zero : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) = 0 := by
  ext; simp

private lemma additivity_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (p q r s : Fin g → ℤ) :
    shift_vector τ (p + r) (q + s) = shift_vector τ p q + shift_vector τ r s := by
  simp only [shift_vector, int_vec_add_cast, mulVec_add]
  abel

private lemma homogeneity_gaussian_theta_transformations (τ : Matrix (Fin g) (Fin g) ℂ) (k : ℤ) (p q : Fin g → ℤ) :
    shift_vector τ (k • p) (k • q) = (k : ℂ) • shift_vector τ p q := by
  simp only [shift_vector, int_vec_smul_cast, mulVec_smul, smul_add]

private def transpose_matrix_of (v : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => v j i

private lemma transpose_matrix_col_action (v : Fin g → Fin g → ℤ) (j : Fin g) :
    (transpose_matrix_of v).map (Int.cast : ℤ → ℂ) *ᵥ Pi.single j 1 = fun i => (v j i : ℂ) := by
  ext i; simp [transpose_matrix_of]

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
    (h_pos_n : 0 < N) (hN2 : 2 ∣ N) {τ τ' R A : Matrix (Fin g) (Fin g) ℂ} {b l : Fin g → ℂ} {c0 : ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (hτ' : symmetric_positive_definite_complex_matrix τ')
    (hF : ∀ z, theta_function_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) =
      exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0) • theta_function_gaussian_theta_transformations_3 N τ z)
    (p q p' q' : Fin g → ℤ) (hl : R *ᵥ shift_vector τ p q = shift_vector τ' p' q') :
    ((2 * Real.pi * I)⁻¹ • (A + Aᵀ)) *ᵥ shift_vector τ p q =
      (fun j => (p j : ℂ)) - Rᵀ *ᵥ fun j => (p' j : ℂ) := by
  have valuation_bound_submodule : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast valuation_bound_submodule
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  set p_vals : Fin g → ℂ := fun j => (p' j : ℂ) with p_prime_complex_def
  set lam : Fin g → ℂ := (N : ℂ) • shift_vector τ p q with is_homogeneous_5
  let F : (Fin g → ℂ) → ℂ := fun z => z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c0
  let E : (Fin g → ℂ) → ℂ := fun z =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (pc ⬝ᵥ τ *ᵥ pc))) - 2 * Real.pi * I * ((N : ℂ) * (pc ⬝ᵥ z))
  let E' : (Fin g → ℂ) → ℂ := fun w =>
    -(Real.pi * I * ((N : ℂ) ^ 2 * (p_vals ⬝ᵥ τ' *ᵥ p_vals))) - 2 * Real.pi * I * ((N : ℂ) * (p_vals ⬝ᵥ w))
  have mixed_sub : ∀ z, exp (F (z + lam) + E z - (E' (R *ᵥ z + b) + F z)) = 1 := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g N τ z h_pos_n hN2 hτ)
    have e1 := congrFun (hF (z + lam)) c
    have e2 := congrFun (hF z) c
    have radius_bound_2 : R *ᵥ (z + lam) + b = (R *ᵥ z + b) + (N : ℂ) • shift_vector τ' p' q' := by
      rw [mulVec_add, is_homogeneous_5, mulVec_smul, hl]
      abel
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 hc
    rw [radius_bound_2, theta_shift_by_lattice_gaussian_theta_transformations_2 hq valuation_bound_submodule τ' hτ'.1, e2, is_homogeneous_5, theta_shift_by_lattice_gaussian_theta_transformations_2 hq valuation_bound_submodule τ hτ.1] at e1
    have key : exp (F (z + lam)) * exp (E z) = exp (E' (R *ᵥ z + b)) * exp (F z) := by
      apply mul_right_cancel₀ hc
      simp only [F, E, E', is_homogeneous_5, hpc, p_prime_complex_def]
      linear_combination (-1 : ℂ) * e1
    rw [exp_sub, div_eq_one_iff_eq (exp_ne_zero _), exp_add (F (z + lam)) (E z),
      exp_add (E' (R *ᵥ z + b)) (F z), key]
  have extended_function_space_existence : ∀ (v : Fin g → ℂ) (t : ℂ),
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
    have h := exp_affine_const_implies_a_zero fun t => by rw [← extended_function_space_existence v t]; exact mixed_sub (t • v)
    rw [← h, dotProduct_add, dotProduct_sub, add_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mulVec_transpose, mulVec_transpose,
      dotProduct_comm v (lam ᵥ* A), ← dotProduct_mulVec, dotProduct_comm v (p_vals ᵥ* R),
      ← dotProduct_mulVec, dotProduct_comm v pc]
  have h_w_nonneg : (A + Aᵀ) *ᵥ lam - (2 * Real.pi * I * N : ℂ) • pc +
      (2 * Real.pi * I * N : ℂ) • (Rᵀ *ᵥ p_vals) = 0 := by
    funext j
    simpa using hW (Pi.single j 1)
  rw [is_homogeneous_5, mulVec_smul] at h_w_nonneg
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

private lemma exp_split_U_V_W (U V W : ℂ) : exp (U - V + W) = exp U * exp (W - V) := by
  rw [← exp_add]
  ring_nf

private lemma lattice_vector_preservation (hInj : even_congruence_implies_lattice_membership) {M : ℕ} (omega1_relation : 0 < M)
    (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (hτ' : symmetric_positive_definite_complex_matrix τ')
    (log_height_div : ∀ z, theta_proportional_gaussian_theta_transformations_3 M τ τ' z (R *ᵥ z)) (p q : Fin g → ℤ) :
    ∃ p'' q'' : Fin g → ℤ, R *ᵥ shift_vector τ p q =
      shift_vector τ' (p + (M : ℤ) • p'') (q + (M : ℤ) • q'') := by
  obtain ⟨κ, hκ, h_kappa_2⟩ := log_height_div (shift_vector τ p q)
  obtain ⟨infinite_place_coefficient_data, h_second_component_14, base_case⟩ := log_height_div 0
  set pc : Fin g → ℂ := fun j => (p j : ℂ) with hpc
  have key : theta_proportional_gaussian_theta_transformations_3 M τ' τ' (shift_vector τ' p q) (R *ᵥ shift_vector τ p q) := by
    refine ⟨κ * exp (-(Real.pi * I * (pc ⬝ᵥ τ *ᵥ pc))) /
      (infinite_place_coefficient_data * exp (-(Real.pi * I * (pc ⬝ᵥ τ' *ᵥ pc)))),
      div_ne_zero (mul_ne_zero hκ (exp_ne_zero _)) (mul_ne_zero h_second_component_14 (exp_ne_zero _)), ?_⟩
    funext c
    have e1 := congrFun h_kappa_2 c
    have e0 := congrFun base_case c
    have field_extension_valuation_closure := theta_quasi_periodicity_main g M τ 0 p q c hτ.1
    have existence_of_t_and_pi := theta_quasi_periodicity_main g M τ' 0 p q c hτ'.1
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul, mulVec_zero, zero_add]
      at e1 e0 field_extension_valuation_closure existence_of_t_and_pi ⊢
    rw [exp_split_U_V_W] at field_extension_valuation_closure existence_of_t_and_pi
    rw [e1, field_extension_valuation_closure, existence_of_t_and_pi, e0, hpc]
    field_simp
  obtain ⟨p'', q'', he⟩ := hInj g M τ' _ _ omega1_relation hM2 hτ' key
  refine ⟨p'', q'', ?_⟩
  rw [he, additivity_gaussian_theta_transformations, homogeneity_gaussian_theta_transformations]
  push_cast
  rfl

private lemma block_matrix_factorization (hInj : even_congruence_implies_lattice_membership) {M : ℕ}
    (omega1_relation : 0 < M) (hM2 : 2 ∣ M)
    {τ τ' R : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (hτ' : symmetric_positive_definite_complex_matrix τ')
    (log_height_div : ∀ z, theta_proportional_gaussian_theta_transformations_3 M τ τ' z (R *ᵥ z)) :
    ∃ P Q S T : Matrix (Fin g) (Fin g) ℤ, congruent_identity_mod_n M (fromBlocks T (-Q) (-S) P) ∧
      R * τ = τ' * P.map (Int.cast : ℤ → ℂ) + Q.map (Int.cast : ℤ → ℂ) ∧
      R = τ' * S.map (Int.cast : ℤ → ℂ) + T.map (Int.cast : ℤ → ℂ) := by
  choose partial_sum_mul_element scale_integer_matrix hf using lattice_vector_preservation hInj omega1_relation hM2 hτ hτ' log_height_div
  refine ⟨transpose_matrix_of fun j => Pi.single j 1 + (M : ℤ) • partial_sum_mul_element (Pi.single j 1) 0,
    transpose_matrix_of fun j => 0 + (M : ℤ) • scale_integer_matrix (Pi.single j 1) 0,
    transpose_matrix_of fun j => 0 + (M : ℤ) • partial_sum_mul_element 0 (Pi.single j 1),
    transpose_matrix_of fun j => Pi.single j 1 + (M : ℤ) • scale_integer_matrix 0 (Pi.single j 1), ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [h, transpose_matrix_of, Pi.single_apply, one_apply, fromBlocks, Matrix.sub_apply]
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

private lemma symplectic_injectivity_mod_M {M : ℕ} (hM : 3 ≤ M)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hc : congruent_identity_mod_n M γ) (hc' : congruent_identity_mod_n M γ')
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (he : numerator_block γ' τ = numerator_block γ τ) :
    γ' = γ := by
  let G : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  set index_type_b_index_type_construction : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) with coeff_zero_ne
  have h_symplectic_4 : index_type_b_index_type_construction ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hl : index_type_b_index_type_construction * γ = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  have hr : γ * index_type_b_index_type_construction = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel G)
    rwa [Submonoid.coe_mul, Submonoid.coe_one] at this
  set δ := index_type_b_index_type_construction * γ' with hδ
  have h_comp_witness : δ ∈ symplecticGroup (Fin g) ℤ := Submonoid.mul_mem _ h_symplectic_4 hγ'
  have hfix : numerator_block δ τ = τ := by
    have siegel_height_bound : symmetric_positive_definite_complex_matrix (numerator_block δ τ) := (spinning_well_defined_on_symplectic_instance g δ τ h_comp_witness hτ).2
    have h1 : numerator_block γ (numerator_block δ τ) = numerator_block γ τ := by
      rw [← (main_result_instance_gaussian_theta_transformations_3 g γ δ τ hγ h_comp_witness hτ).1, hδ, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, he]
    have h2 := congrArg (numerator_block index_type_b_index_type_construction) h1
    rw [← (main_result_instance_gaussian_theta_transformations_3 g index_type_b_index_type_construction γ _ h_symplectic_4 hγ siegel_height_bound).1,
      ← (main_result_instance_gaussian_theta_transformations_3 g index_type_b_index_type_construction γ τ h_symplectic_4 hγ hτ).1, hl, identity_fixes_period_matrix_proof,
      identity_fixes_period_matrix_proof] at h2
    exact h2
  obtain ⟨k, hk, house_pow_le_pow_house⟩ := spinning_fixed_point_has_finite_order g δ τ h_comp_witness hτ hfix
  have h_local_choice : congruent_identity_mod_n M δ := by
    intro i j
    have hsub : δ - 1 = index_type_b_index_type_construction * ((γ' - 1) - (γ - 1)) := by
      rw [hδ, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hl, Matrix.mul_one]
      abel
    rw [hsub, Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (by
      rw [Matrix.sub_apply]; exact dvd_sub (hc' l j) (hc l j)) _
  have h1 := main_result_36 (Fin g ⊕ Fin g) δ M k hM hk house_pow_le_pow_house h_local_choice
  calc γ' = γ * δ := by rw [hδ, ← Matrix.mul_assoc, hr, Matrix.one_mul]
    _ = γ := by rw [h1, Matrix.mul_one]

private def scaled_integer_vector (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def theta_shift_exponent (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (scaled_integer_vector N p ⬝ᵥ τ *ᵥ scaled_integer_vector N p)) -
    2 * Real.pi * I * (scaled_integer_vector N p ⬝ᵥ z)

private lemma theta_shift_formula_gaussian_theta_transformations_3 (hQ : theta_quasi_periodicity_gaussian_theta_transformations_3) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    theta_function_gaussian_theta_transformations_3 N τ (z + (N : ℂ) • shift_vector τ p q) =
      exp (theta_shift_exponent N τ p z) • theta_function_gaussian_theta_transformations_3 N τ z := by
  funext c
  simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
  rw [theta_shift_by_lattice_gaussian_theta_transformations_2 hQ hN τ hτ z p q c]
  have ratio_le_sum_cross : scaled_integer_vector N p = (N : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp [scaled_integer_vector]
  simp only [theta_shift_exponent, ratio_le_sum_cross, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring_nf

private lemma affine_map_differentiable (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma theta_transformation_gaussian_factor (hV : theta_nonvanishing_gaussian_theta_transformations_5) (hI : even_congruence_implies_lattice_membership)
    {N : ℕ} (h_pos_n : 0 < N) (hN2 : 2 ∣ N) {τ τ' R : Matrix (Fin g) (Fin g) ℂ} {b : Fin g → ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (hτ' : symmetric_positive_definite_complex_matrix τ') (log_height_div : ∀ z, theta_proportional_gaussian_theta_transformations_3 N τ τ' z (R *ᵥ z + b)) :
    ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
      theta_function_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) = exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) •
        theta_function_gaussian_theta_transformations_3 N τ z := by
  have hD := riemann_theta_function_differentiable
  have hQ := theta_quasi_periodicity_main
  have hE := quasi_periodicity_implies_exp_form_gaussian_theta_transformations_2
  have valuation_bound_submodule : N ≠ 0 := by omega
  choose κ h_nonneg_expression hκ using log_height_div
  have hθ : ∀ z, theta_function_gaussian_theta_transformations_3 N τ z ≠ 0 := fun z => hV g N τ z h_pos_n hN2 hτ
  have hcomp : ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 N τ z c ≠ 0 →
      κ z = theta_series_with_shift_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) c / theta_series_with_shift_gaussian_theta_transformations_3 N τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, theta_series_with_shift_gaussian_theta_transformations_3 N τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ z in nhds z0, theta_series_with_shift_gaussian_theta_transformations_3 N τ z c ≠ 0 :=
      (hD g N τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) c) z0 :=
      ((hD g N τ' c hτ').comp (affine_map_differentiable R b)) z0
    have hden : DifferentiableAt ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 N τ z c) z0 := hD g N τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [aeval_homogeneous_scaling_independence_valuation] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (N : ℂ) • shift_vector τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        theta_function_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b + R *ᵥ ((N : ℂ) • shift_vector τ p q)) =
        (κ (z + (N : ℂ) • shift_vector τ p q) * exp (theta_shift_exponent N τ p z) / κ z) •
          theta_function_gaussian_theta_transformations_3 N τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ ((N : ℂ) • shift_vector τ p q) =
          R *ᵥ (z + (N : ℂ) • shift_vector τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, theta_shift_formula_gaussian_theta_transformations_3 hQ valuation_bound_submodule hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [h_nonneg_expression z]
    obtain ⟨p', q', hpq⟩ := hI g N τ' (R *ᵥ 0 + b)
      (R *ᵥ 0 + b + R *ᵥ ((N : ℂ) • shift_vector τ p q)) h_pos_n hN2 hτ'
      ⟨_, div_ne_zero (mul_ne_zero (h_nonneg_expression _) (exp_ne_zero _)) (h_nonneg_expression 0), hshift 0⟩
    have radius_bound_2 : R *ᵥ ((N : ℂ) • shift_vector τ p q) = (N : ℂ) • shift_vector τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (scaled_integer_vector N p' ᵥ* R) +
        (2 * Real.pi * I) • scaled_integer_vector N p,
      -(Real.pi * I * (scaled_integer_vector N p' ⬝ᵥ τ' *ᵥ scaled_integer_vector N p')) -
        2 * Real.pi * I * (scaled_integer_vector N p' ⬝ᵥ b) +
        Real.pi * I * (scaled_integer_vector N p ⬝ᵥ τ *ᵥ scaled_integer_vector N p), fun z => ?_⟩
    have hz := hshift z
    rw [radius_bound_2, theta_shift_formula_gaussian_theta_transformations_3 hQ valuation_bound_submodule hτ'.1] at hz
    have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient := smul_left_injective ℂ (hV g N τ' (R *ᵥ z + b) h_pos_n hN2 hτ') hz
    have v_le_bound_expr : κ (z + (N : ℂ) • shift_vector τ p q) =
        exp (theta_shift_exponent N τ' p' (R *ᵥ z + b) - theta_shift_exponent N τ p z) * κ z := by
      rw [exp_sub, aeval_homogeneous_scalar_mul_polynomial_kernel_quotient]
      field_simp [h_nonneg_expression z, exp_ne_zero]
    rw [v_le_bound_expr]
    congr 2
    simp only [theta_shift_exponent, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, last_witness⟩ := hE g N τ κ (by omega) hτ hdiff h_nonneg_expression hper
  exact ⟨A, l, c, fun z => by rw [hκ z, last_witness z]⟩

private lemma transformation_matrix_inverse_transpose (hInj : even_congruence_implies_lattice_membership)
    (hnz : theta_nonvanishing_gaussian_theta_transformations_5) {M : ℕ} (hM : 3 ≤ M) (hM2 : 2 ∣ M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hcong : congruent_identity_mod_n M γ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    {A : Matrix (Fin g) (Fin g) ℂ} {h : (Fin g → ℂ) → ℂ}
    (hθ : ∀ z c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A *ᵥ z) c = h z * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) :
    A = (denominator_block γ τ)⁻¹ᵀ := by
  have omega1_relation : 0 < M := by omega
  have hτ' : symmetric_positive_definite_complex_matrix (numerator_block γ τ) := (spinning_well_defined_on_symplectic_instance g γ τ hγ hτ).2
  have log_height_div : ∀ z, theta_proportional_gaussian_theta_transformations_3 M τ (numerator_block γ τ) z (A *ᵥ z) := by
    intro z
    obtain ⟨c, hc⟩ := Function.ne_iff.mp (hnz g M (numerator_block γ τ) (A *ᵥ z) omega1_relation hM2 hτ')
    have hz : h z ≠ 0 := by
      intro h0
      apply hc
      simp only [theta_function_gaussian_theta_transformations_3, Pi.zero_apply]
      rw [hθ z c, h0, zero_mul]
    refine ⟨h z, hz, funext fun c => ?_⟩
    simp only [theta_function_gaussian_theta_transformations_3, Pi.smul_apply, smul_eq_mul]
    exact hθ z c
  obtain ⟨all_coordinates_algebraic, l, c0, hF⟩ := theta_transformation_gaussian_factor hnz hInj omega1_relation hM2 (b := 0) hτ hτ'
    (by simpa only [add_zero] using log_height_div)
  obtain ⟨P, Q, S, T, h_8, h_final_bound_4, hR⟩ := block_matrix_factorization hInj omega1_relation hM2 hτ hτ' log_height_div
  set B : Matrix (Fin g) (Fin g) ℂ := (2 * Real.pi * I)⁻¹ • (all_coordinates_algebraic + all_coordinates_algebraicᵀ) with b_def
  have h_is_symm : B.IsSymm := by
    rw [IsSymm, b_def, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have h_linear_map := theta_transformation_linear_relation theta_quasi_periodicity_main hnz omega1_relation hM2 hτ hτ' hF
  have h_quotient_proj_single : ∀ j, shift_vector τ (Pi.single j 1) 0 = τ *ᵥ Pi.single j 1 := by
    intro j; rw [shift_vector, int_single_cast_eq_single, int_zero_vec_cast_eq_zero, add_zero]
  have h_quotient_single : ∀ j, shift_vector τ 0 (Pi.single j 1) = Pi.single j 1 := by
    intro j; rw [shift_vector, int_single_cast_eq_single, int_zero_vec_cast_eq_zero, mulVec_zero, zero_add]
  have h_matrix_action : B * τ = 1 - Aᵀ * P.map (Int.cast : ℤ → ℂ) := by
    refine matrix_eq_of_col_vec_eq fun j => ?_
    have h := h_linear_map (Pi.single j 1) 0 (fun i => P i j) (fun i => Q i j) (by
      rw [h_quotient_proj_single, mulVec_mulVec, h_final_bound_4, add_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col,
        matrix_mulVec_single_eq_col]
      rfl)
    rw [h_quotient_proj_single, mulVec_mulVec, int_single_cast_eq_single] at h
    rw [h, sub_mulVec, one_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col]
  have hBS : B = -(Aᵀ * S.map (Int.cast : ℤ → ℂ)) := by
    refine matrix_eq_of_col_vec_eq fun j => ?_
    have h := h_linear_map 0 (Pi.single j 1) (fun i => S i j) (fun i => T i j) (by
      rw [h_quotient_single, hR, add_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col, matrix_mulVec_single_eq_col]
      rfl)
    rw [h_quotient_single, int_zero_vec_cast_eq_zero, zero_sub] at h
    rw [h, neg_mulVec, ← mulVec_mulVec, matrix_mulVec_single_eq_col]
  obtain ⟨h_action, hact, hinv⟩ :=
    symplectic_block_decomposition_gaussian_theta_transformations_2 τ (numerator_block γ τ) A B P Q S T hτ.1 hτ'.1 h_is_symm hBS h_matrix_action h_final_bound_4 hR
  have heq := symplectic_injectivity_mod_M hM hγ h_action hcong h_8 hτ hact.symm
  have hn : ∀ X : Matrix (Fin g) (Fin g) ℤ, (-X).map (Int.cast : ℤ → ℂ) = -X.map Int.cast := by
    intro X; ext; simp
  have hden : denominator_block (fromBlocks T (-Q) (-S) P) τ =
      P.map (Int.cast : ℤ → ℂ) - S.map (Int.cast : ℤ → ℂ) * τ := by
    simp only [denominator_block, fromBlocks_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    rw [hn, neg_mul, neg_add_eq_sub]
  have h_extra_37 : Aᵀ = (denominator_block γ τ)⁻¹ := by
    rw [← heq, hden]
    exact (inv_eq_left_inv hinv).symm
  rw [← h_extra_37, transpose_transpose]

theorem main_theorem_nine_result : main_theorem_nine_theta_transformation_uniqueness := by
  intro hInj hnz g
  refine ⟨6, by norm_num, fun M hM hK γ hγ hcong τ hτ A h hθ => ⟨?_, ?_⟩⟩
  · exact isUnit_iff_ne_zero.2 (spinning_well_defined_on_symplectic_instance g γ τ hγ hτ).1
  · have reduction_coordinate_height_dichotomy : 6 ≤ M := Nat.le_of_dvd hM hK
    exact transformation_matrix_inverse_transpose hInj hnz (by omega)
      (dvd_trans (by norm_num : (2 : ℕ) ∣ 6) hK) hγ hcong hτ hθ

end bounded_height_framework_2.gaussian_theta_transformations

