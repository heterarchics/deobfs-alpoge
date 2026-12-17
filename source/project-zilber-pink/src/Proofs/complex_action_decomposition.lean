import Proofs.siegel_parabolic_block_matrix

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds

namespace complex_action_theta
variable {g : ℕ}

def embed_left_real (v : fin_g_coproduct g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def embed_right_real (v : fin_g_coproduct g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem complex_action_decomposition (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) : affine_transform τ v = embed_left_real v - τ *ᵥ embed_right_real v := by
  funext i
  simp [affine_transform, embed_left_real, embed_right_real, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem imaginary_part_dot_product_complex_action_theta (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) : bounded_mem τ v = embed_right_real v ⬝ᵥ affine_transform τ v := rfl

theorem real_part_commutes_with_map (τ : triplet_structure g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem imaginary_part_commutes_with_map (τ : triplet_structure g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem imaginary_map_det_is_unit {τ : triplet_structure g} (h : τ ∈ symm_implies g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem complex_action_surjective {τ : triplet_structure g} (h : τ ∈ symm_implies g) : Function.Surjective (affine_transform τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (imaginary_map_det_is_unit h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [complex_action_decomposition]
  have e : embed_right_real (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, real_part_commutes_with_map]
    simp [embed_left_real, b]
  · rw [Pi.sub_apply, sub_im, e, imaginary_part_commutes_with_map, ha]
    simp [embed_left_real]

theorem integer_action_cast_compat (γ : matrix_over g ℤ) (v : fin_g_coproduct g → ℝ) :
    (fun i => ((toR (omega_is_good γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, omega_is_good, mulVec, dotProduct]

theorem J_int_cast_eq_J_complex : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem symplectic_block_identities_complex_action_theta (γ : multiplicative_submultiplicative g) {A B C D : triplet_structure g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have exists_integer_valued_element_sharing_kernel : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix exists_integer_valued_element_sharing_kernel
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, J_int_cast_eq_J_complex, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem den_maps_into_group (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem den_det_is_unit (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem mem_open_map_mul (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : triplet_structure g) (-τ) =
      fromCols (1 : triplet_structure g) (-multiplicative_action_instance γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := den_det_is_unit h2 γ h
  have hs : (multiplicative_action_instance γ.1 τ)ᵀ = multiplicative_action_instance γ.1 τ := (den_maps_into_group h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : triplet_structure g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := symplectic_block_identities_complex_action_theta γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : multiplicative_action_instance γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [multiplicative_action_instance, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize multiplicative_action_instance γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have matrix_right_inverse : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have q_bracket_bound : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, matrix_right_inverse, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, g_inverse_lipschitz]; simp
  have pm_identity : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, matrix_right_inverse, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, eventually_property_c_at_top, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv q_bracket_bound]; noncomm_ring
  · rw [← pm_identity, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem complex_action_equiv (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) :
    transformed_vector_theta_series_lie_algebra γ.1 τ (affine_transform τ v) = affine_transform (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ v) := by
  rw [transformed_vector_theta_series_lie_algebra, affine_transform, affine_transform, mulVec_mulVec, mem_open_map_mul h2 γ h, ← mulVec_mulVec, ← integer_action_cast_compat]


theorem add_mul_single_index_vector_analyticity (x y : ℂ) : exp_decay_factor (x + y) = exp_decay_factor x * exp_decay_factor y := by
  rw [exp_decay_factor, exp_decay_factor, exp_decay_factor, ← Complex.exp_add]; ring_nf

theorem theta_zero_x : exp_decay_factor 0 = 1 := by simp [exp_decay_factor]

theorem theta_integer_eq_one (n : ℤ) : exp_decay_factor n = 1 := by
  rw [exp_decay_factor]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem norm_graded_complex_eigenspace (w : ℂ) : ‖exp_decay_factor w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [exp_decay_factor, Complex.norm_exp]; congr 1; simp [mul_re]

theorem box_f_component (m : ℕ) (f : triplet_structure g → (Fin g → ℂ) → ℂ) (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) :
    f τ (affine_transform τ v) = alg_hom_rename m f τ v * exp_decay_factor (m * bounded_mem τ v) := by
  rw [alg_hom_rename, mul_assoc, ← add_mul_single_index_vector_analyticity, neg_add_cancel, theta_zero_x, mul_one]

theorem quadratic_form_transformation (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) :
    bounded_mem (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ v) =
      affine_transform τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ affine_transform τ v + bounded_mem τ v := by
  have hd := den_det_is_unit h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : triplet_structure g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : embed_right_real (toR (omega_is_good γ.1) *ᵥ v) = C *ᵥ embed_left_real v + D *ᵥ embed_right_real v := by
    funext j
    have := congrFun (integer_action_cast_compat γ.1 v) (.inr j)
    rw [embed_right_real, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ embed_left_real v + D *ᵥ embed_right_real v = C *ᵥ affine_transform τ v + den γ.1 τ *ᵥ embed_right_real v := by
    rw [complex_action_decomposition, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [imaginary_part_dot_product_complex_action_theta, imaginary_part_dot_product_complex_action_theta, ← complex_action_equiv h2 γ h, transformed_vector_theta_series_lie_algebra, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ affine_transform τ v)]

theorem shift_neg_x (v : fin_g_coproduct g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    embed_right_real (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = embed_right_real v - fun i => (a₀ i : ℂ) := by
  funext i; simp [embed_right_real, sub_eq_add_neg]

theorem shift_pos (v : fin_g_coproduct g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    embed_left_real (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = embed_left_real v + fun i => (b₀ i : ℂ) := by
  funext i; simp [embed_left_real]

theorem shift_formula_complex_action_theta (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    affine_transform τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      affine_transform τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [complex_action_decomposition, complex_action_decomposition, shift_neg_x, shift_pos, mulVec_sub]; abel

theorem J_matrix_dot_product (l v : fin_g_coproduct g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem symmetric_tau_quadratic_identity {τ : triplet_structure g} (hτ : τᵀ = τ) (m : ℕ) (v : fin_g_coproduct g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • affine_transform τ v))) +
      -((m : ℂ) * bounded_mem τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * bounded_mem τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ embed_right_real v) = embed_right_real v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ embed_right_real v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ embed_left_real v := by
    rw [J_matrix_dot_product]; simp [dotProduct, embed_right_real, embed_left_real, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [imaginary_part_dot_product_complex_action_theta, imaginary_part_dot_product_complex_action_theta, complex_action_decomposition, complex_action_decomposition, shift_neg_x, shift_pos, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (embed_right_real v) (fun i => (b₀ i : ℂ))

theorem theta_cancellation (m X Y F d : ℂ) : d * exp_decay_factor (m * X) * F * exp_decay_factor (-(m * (X + Y))) = d * (F * exp_decay_factor (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, add_mul_single_index_vector_analyticity]
  have := add_mul_single_index_vector_analyticity (m * X) (-(m * X))
  rw [add_neg_cancel, theta_zero_x] at this
  linear_combination (-(d * F * exp_decay_factor (-(m * Y)))) * this

theorem theta_rearrangement_additive {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : exp_decay_factor P * F * exp_decay_factor Q = exp_decay_factor R * (F * exp_decay_factor S) := by
  have : exp_decay_factor P * exp_decay_factor Q = exp_decay_factor R * exp_decay_factor S := by rw [← add_mul_single_index_vector_analyticity, ← add_mul_single_index_vector_analyticity, h, add_mul_single_index_vector_analyticity (R + S), theta_integer_eq_one, mul_one]
  linear_combination F * this

theorem theta_rearrangement_subtractive {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : exp_decay_factor R * F * exp_decay_factor Q = exp_decay_factor P * (F * exp_decay_factor S) := by
  have : exp_decay_factor R * exp_decay_factor Q = exp_decay_factor P * exp_decay_factor S := by
    rw [← add_mul_single_index_vector_analyticity, ← add_mul_single_index_vector_analyticity, show P + S = R + Q + n by linear_combination h, add_mul_single_index_vector_analyticity (R + Q), theta_integer_eq_one, mul_one]
  linear_combination F * this

theorem imaginary_part_complex_action_theta_2 (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) :
    (fun i => (affine_transform τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [complex_action_decomposition, Pi.sub_apply, sub_im, show embed_right_real v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, imaginary_part_commutes_with_map]
  simp [embed_left_real]

theorem imaginary_part_complex_action_theta_3 (τ : triplet_structure g) (v : fin_g_coproduct g → ℝ) : (bounded_mem τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (affine_transform τ v i).im := by
  simp [imaginary_part_dot_product_complex_action_theta, embed_right_real, dotProduct, Complex.im_sum]

theorem imaginary_part_dot_product_identity {τ : triplet_structure g} (h : τ ∈ symm_implies g) (v : fin_g_coproduct g → ℝ) :
    (fun i => (affine_transform τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (affine_transform τ v i).im) = -(bounded_mem τ v).im := by
  rw [imaginary_part_complex_action_theta_3, imaginary_part_complex_action_theta_2, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (imaginary_map_det_is_unit h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem twisted_discriminant (h2 : symplectic_action_axiom) (Γ : Subgroup (multiplicative_submultiplicative g)) (k m : ℕ) (f : triplet_structure g → (Fin g → ℂ) → ℂ) :
    jacobi_form_conditions Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ symm_implies g} ∧ automorphic_transformation_property Γ k m (alg_hom_rename m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [alg_hom_rename, alg_hom_rename, ← complex_action_equiv h2 γ h, hf.inv γ hγ τ h, quadratic_form_transformation h2 γ h v, theta_cancellation]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [alg_hom_rename, alg_hom_rename, shift_formula_complex_action_theta, hf.cross_rel τ h (affine_transform τ v) a₀ b₀]
      exact theta_rearrangement_additive _ _ (symmetric_tau_quadratic_identity h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (affine_transform (multiplicative_action_instance γ.1 τ) v)
      rw [imaginary_part_dot_product_identity (den_maps_into_group h2 γ h)] at hb
      rw [alg_hom_rename, norm_mul, norm_graded_complex_eigenspace]
      have e1 : (-((m : ℂ) * bounded_mem (multiplicative_action_instance γ.1 τ) v)).im = -(m * (bounded_mem (multiplicative_action_instance γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (bounded_mem (multiplicative_action_instance γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := complex_action_surjective h z
      rw [complex_action_equiv h2 γ h v, box_f_component m f (multiplicative_action_instance γ.1 τ) (toR (omega_is_good γ.1) *ᵥ v), hi γ hγ τ h v, box_f_component m f τ v, quadratic_form_transformation h2 γ h v,
        mul_add, add_mul_single_index_vector_analyticity]
      ring
    · obtain ⟨v, rfl⟩ := complex_action_surjective h z
      rw [← shift_formula_complex_action_theta τ v a₀ b₀, box_f_component m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        box_f_component m f τ v]
      exact theta_rearrangement_subtractive _ _ (symmetric_tau_quadratic_identity h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := complex_action_surjective (den_maps_into_group h2 γ h) z
      have boolean_component_weight := hC τ h hp v
      rw [imaginary_part_dot_product_identity (den_maps_into_group h2 γ h), box_f_component m f (multiplicative_action_instance γ.1 τ) v, norm_mul, norm_graded_complex_eigenspace]
      have e1 : ((m : ℂ) * bounded_mem (multiplicative_action_instance γ.1 τ) v).im = m * (bounded_mem (multiplicative_action_instance γ.1 τ) v).im := by simp
      rw [e1]
      generalize (bounded_mem (multiplicative_action_instance γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right boolean_component_weight (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end complex_action_theta

theorem automorphic_form_characterization_under_h2 (h2 : symplectic_action_axiom) : automorphic_form_characterization := fun _ =>
  ⟨fun _ h => ⟨complex_action_theta.complex_action_surjective h, fun γ v => complex_action_theta.complex_action_equiv h2 γ h v⟩, fun Γ k m f => complex_action_theta.twisted_discriminant h2 Γ k m f⟩

end theta_series_lie_algebra.siegel_parabolic_covering
