import Proofs.symplectic_block_matrix_3

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.block_matrix_decomposition_2
open Matrix Complex matrix_quadratic_form_bounds

variable {g r : ℕ}

def submatrix_reindex {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def central_element (T : triplet_structure (g + r)) : triplet_structure r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem matrix_equality_via_reindex {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem reindex_sum_matrix_entrywise {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    submatrix_reindex A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [submatrix_reindex]

theorem block_decomposition_recovers_components (a : triplet_structure g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : triplet_structure r) :
    delta_i (submatrix_reindex (fromBlocks a b c d)) = a ∧ twist_unit (submatrix_reindex (fromBlocks a b c d)) = b ∧ central_element (submatrix_reindex (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => reindex_sum_matrix_entrywise _ (.inl i) (.inl j), Matrix.ext fun i j => reindex_sum_matrix_entrywise _ (.inl i) (.inr j),
    Matrix.ext fun i j => reindex_sum_matrix_entrywise _ (.inr i) (.inr j)⟩

theorem symmetric_matrix_block_reconstruction {T : triplet_structure (g + r)} (hT : T.IsSymm) : T = submatrix_reindex (fromBlocks (delta_i T) (twist_unit T) (twist_unit T)ᵀ (central_element T)) :=
  matrix_equality_via_reindex fun x y => by
    rw [reindex_sum_matrix_entrywise]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem complexify_preserves_matrix_mul (A : Matrix l m ℝ) (B : Matrix m n ℝ) : real_cast_bound_at_level (A * B) = real_cast_bound_at_level A * real_cast_bound_at_level B := Matrix.map_mul (f := ofRealHom)
theorem real_part_of_complex_times_real_matrix (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * real_cast_bound_at_level B).map re = A.map re * B := by
  ext i j; simp [real_cast_bound_at_level, Matrix.mul_apply, re_sum]
theorem imaginary_part_of_complex_times_real_matrix (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * real_cast_bound_at_level B).map im = A.map im * B := by
  ext i j; simp [real_cast_bound_at_level, Matrix.mul_apply, im_sum]
theorem transpose_real_part_mul_commutes_with_im (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((real_cast_bound_at_level A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [real_cast_bound_at_level, Matrix.mul_apply, im_sum]
end

theorem tau_mul_complex_vector_decomposition (τ : triplet_structure g) (v : is_product_function g r ℂ) : tau_matrix τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [tau_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem tau_mul_real_vector_real_part (τ : triplet_structure g) (v : is_product_function g r ℝ) : (tau_matrix τ * real_cast_bound_at_level v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [tau_mul_complex_vector_decomposition, ← real_part_of_complex_times_real_matrix]; ext i j; rfl

theorem tau_mul_real_vector_imaginary_part (τ : triplet_structure g) (v : is_product_function g r ℝ) : (tau_matrix τ * real_cast_bound_at_level v).map im = -(τ.map im * v.toRows₂) := by
  rw [tau_mul_complex_vector_decomposition, ← imaginary_part_of_complex_times_real_matrix]; ext i j; exact zero_sub _

theorem block_decomposition_action_identity {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : tau_matrix (delta_i T) * real_cast_bound_at_level (abs_ev T) = twist_unit T := by
  have hu : IsUnit ((delta_i T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := tau_mul_real_vector_real_part (delta_i T) (abs_ev T)
  have h2 := tau_mul_real_vector_imaginary_part (delta_i T) (abs_ev T)
  conv_rhs at h1 => rw [abs_ev, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [abs_ev, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem additive_in_weights {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (S : triplet_structure r) : T + corner_pair g S = scaled_y0 (delta_i T) (abs_ev T) (at_5 T + S) := by
  rw [scaled_y0, block_decomposition_action_identity hT, at_5, add_right_comm, add_sub_cancel_right]
  refine matrix_equality_via_reindex fun x y => ?_
  rw [Matrix.add_apply, show corner_pair g S = submatrix_reindex _ from rfl, reindex_sum_matrix_entrywise, ← submatrix_reindex, reindex_sum_matrix_entrywise]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem half_transpose_product_is_symmetric (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem block_construction_inverse {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : is_product_function g r ℝ) {s : triplet_structure r} (hs : s.IsSymm) :
    scaled_y0 τ v s ∈ extended_siegel_domain g r ∧ delta_i (scaled_y0 τ v s) = τ ∧ abs_ev (scaled_y0 τ v s) = v ∧ at_5 (scaled_y0 τ v s) = s := by
  have h1 : delta_i (scaled_y0 τ v s) = τ := (block_decomposition_recovers_components _ _ _ _).1
  have h2 : twist_unit (scaled_y0 τ v s) = tau_matrix τ * real_cast_bound_at_level v := (block_decomposition_recovers_components _ _ _ _).2.1
  have h3 : abs_ev (scaled_y0 τ v s) = v := by
    rw [abs_ev, h1, h2, tau_mul_real_vector_real_part, tau_mul_real_vector_imaginary_part, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (half_transpose_product_is_symmetric _ _))).submatrix _, (congrArg (· ∈ symm_implies g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [at_5, h2, h3, ← central_element, show central_element (scaled_y0 τ v s) = _ from (block_decomposition_recovers_components _ _ _ _).2.2, sub_add_cancel]

theorem membership_positive_definite_iff {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : T ∈ symm_implies (g + r) ↔ ((at_5 T).map im).PosDef := by
  have hY : ((delta_i T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((delta_i T).map im) ((twist_unit T).map im) ((twist_unit T).map im)ᴴ ((central_element T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [symmetric_matrix_block_reconstruction hT.1, submatrix_reindex, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (at_5 T).map im = (central_element T).map im - ((twist_unit T).map im)ᴴ * ((delta_i T).map im)⁻¹ * (twist_unit T).map im := by
    have h1 := transpose_real_part_mul_commutes_with_im (abs_ev T).toRows₂ (twist_unit T)
    have h2 := imaginary_part_of_complex_times_real_matrix (twist_unit T)ᵀ (abs_ev T).toRows₂
    have h3 : (((delta_i T).map im)⁻¹)ᵀ = ((delta_i T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [abs_ev, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [abs_ev, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [at_5, central_element, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ symm_implies (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem conjugation_of_block_matrix (τ : triplet_structure g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : triplet_structure r) :
    extract_row_from_torus (submatrix_reindex (fromBlocks τ Z Z' W)) = (fromBlocks (extract_row_from_torus τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (g_inverse_lipschitz g r).symm finSumFinEquiv.symm := by
  have e : (1 : triplet_structure (g + r)) = submatrix_reindex (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, submatrix_reindex, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, extract_row_from_torus, e]
  rcases x with (i | i) | i | i
  · exact (reindex_sum_matrix_entrywise _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (reindex_sum_matrix_entrywise _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (reindex_sum_matrix_entrywise _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (reindex_sum_matrix_entrywise _ (.inr i) y).trans (by cases y <;> rfl)

theorem param_matrix {γ : matrix_over g ℂ} {τ τ' d : triplet_structure g} (hτ : τ'.IsSymm) (h : γ * extract_row_from_torus τ = extract_row_from_torus τ' * d) (v : is_product_function g r ℝ) (s : triplet_structure r) :
    six_zero_instance γ (real_cast_bound_at_level v) s * extract_row_from_torus (submatrix_reindex (r := r) (fromBlocks τ 0 0 0)) =
      extract_row_from_torus (scaled_y0 τ' v s) * submatrix_reindex (fromBlocks d (real_cast_bound_at_level v.toRows₂) 0 1) := by
  rw [scaled_y0, ← submatrix_reindex, conjugation_of_block_matrix, conjugation_of_block_matrix, six_zero_instance, fromBlocks_2, submatrix_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show real_cast_bound_at_level v.toRows₂ = (real_cast_bound_at_level v).toRows₂ from rfl]
  generalize real_cast_bound_at_level v = V
  have e1 : (tau_matrix τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * extract_row_from_torus τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, tau_matrix, extract_row_from_torus, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : extract_row_from_torus τ' * V.toRows₂ + fromRows (tau_matrix τ' * V) 0 = V := by
    rw [tau_mul_complex_vector_decomposition, extract_row_from_torus, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have g_inverse_lipschitz : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (tau_matrix τ' * V) - (tau_matrix τ' * V)ᵀ * V.toRows₂ := by
    have eventually_property_c_at_top : Vᵀ * J (Fin g) ℂ * (fromRows (tau_matrix τ' * V) 0 : is_product_function g r ℂ) = V.toRows₂ᵀ * (tau_matrix τ' * V) := by
      generalize tau_matrix τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← eventually_property_c_at_top, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (extract_row_from_torus τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (extract_row_from_torus τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, g_inverse_lipschitz]
    ext (i | i) j
    · simp; ring
    · simp

theorem matrix_times_conjugation_block_formula {G : ℕ} (A : matrix_over G ℂ) (T : triplet_structure G) :
    A * extract_row_from_torus T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [extract_row_from_torus, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem rational_conjugation_uniqueness {G : ℕ} {α : matrix_over G ℚ} {T T' k k' : triplet_structure G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * extract_row_from_torus T * k = extract_row_from_torus T' * k') : mobius_transform_matrix_quadratic_form_bounds α T = T' := by
  rw [matrix_times_conjugation_block_formula, extract_row_from_torus, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [mobius_transform_matrix_quadratic_form_bounds, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem map_j_ideal {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem ring_hom_commutes_with_block_matrix_decomposition_3 (γ : matrix_over g ℚ) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) (f : ℚ →+* ℂ) :
    (six_zero_instance γ b c).map f = six_zero_instance (γ.map f) (b.map f) (c.map f) := by
  rw [six_zero_instance, six_zero_instance, ← map_j_ideal f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [fromBlocks_2, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem action_preserves_structure (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : is_product_function g r ℝ) (s : triplet_structure r) {γ : matrix_over g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance γ b c) (scaled_y0 τ v s) =
      scaled_y0 (mobius_transform_matrix_quadratic_form_bounds γ τ) (toR γ * v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (toR γ * v))) := by
  have hs := (((choice_q_H_pi_bound g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [mobius_transform_matrix_quadratic_form_bounds, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * extract_row_from_torus τ = extract_row_from_torus (mobius_transform_matrix_quadratic_form_bounds γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [matrix_times_conjugation_block_formula, extract_row_from_torus, fromRows_mul, Matrix.one_mul, mobius_transform_matrix_quadratic_form_bounds, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← map_j_ideal (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : triplet_structure g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (submatrix_reindex (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [submatrix_reindex, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), real_cast_bound_at_level (map_to_real_x A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [real_cast_bound_at_level, map_to_real_x]
  have q_bracket_bound : real_cast_bound_at_level (toR γ * v) = γ.map (Rat.castHom ℂ) * real_cast_bound_at_level v := by rw [complexify_preserves_matrix_mul, ← q]; rfl
  have pm_identity : real_cast_bound_at_level (make_tuple (map_to_real_x b) (toR γ * v)) = make_tuple (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * real_cast_bound_at_level v) := by
    rw [← q_bracket_bound, ← q, make_tuple, make_tuple, ← map_j_ideal ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← real_cast_bound_at_level, ← real_cast_bound_at_level, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul, complexify_preserves_matrix_mul]
    rfl
  refine rational_conjugation_uniqueness (hk 1 (real_cast_bound_at_level v.toRows₂) (by simp)) (hk _ (real_cast_bound_at_level (toR γ * v + map_to_real_x b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← param_matrix hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← param_matrix hs.1 h1,
    ← Matrix.mul_assoc, show (six_zero_instance γ b c).map (Rat.cast : ℚ → ℂ) = _ from ring_hom_commutes_with_block_matrix_decomposition_3 γ b c (Rat.castHom ℂ),
    (((double_poly_map g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← pm_identity, ← q_bracket_bound, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [real_cast_bound_at_level] <;> ring

theorem den_det_invariance (double_poly_map : symplectic_embedding_axioms) (γ : multiplicative_submultiplicative (g + r)) (h : fixes_low_vectors γ) (T : triplet_structure (g + r)) :
    (den γ.1 T).det = (den (submatrix_top_left_sum_type γ.1) (delta_i T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (double_poly_map g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (g_inverse_lipschitz g r x)) (g_inverse_lipschitz g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [six_zero_instance, fromBlocks_2]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [six_zero_instance, fromBlocks_2]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [six_zero_instance, fromBlocks_2]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [six_zero_instance, fromBlocks_2]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [six_zero_instance, fromBlocks_2, one_apply]))
  have e1 : den γ.1 T = submatrix_reindex (fromBlocks (den (submatrix_top_left_sum_type γ.1) (delta_i T)) (twist_unit (den γ.1 T)) 0 1) := matrix_equality_via_reindex fun x y => by
    rw [reindex_sum_matrix_entrywise]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, submatrix_top_left_sum_type, delta_i]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, submatrix_reindex, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem matrix_content : ContinuousOn abs_ev (extended_siegel_domain g r) ∧ ContinuousOn at_5 (extended_siegel_domain g r) := by
  have t : Continuous fun T : extended_siegel_domain g r => delta_i T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : extended_siegel_domain g r => twist_unit T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : extended_siegel_domain g r => central_element T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : extended_siegel_domain g r => ((delta_i T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : extended_siegel_domain g r => abs_ev T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : extended_siegel_domain g r => real_cast_bound_at_level (abs_ev T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : extended_siegel_domain g r => (real_cast_bound_at_level (abs_ev T.1).toRows₂)ᵀ * twist_unit T.1 + (twist_unit T.1)ᵀ * real_cast_bound_at_level (abs_ev T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem continuous_triple_product : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => scaled_y0 p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => (real_cast_bound_at_level p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => real_cast_bound_at_level p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => tau_matrix p.1 * real_cast_bound_at_level p.2.1 := by
    simp only [tau_mul_complex_vector_decomposition]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r =>
      (real_cast_bound_at_level p.2.1.toRows₂)ᵀ * (tau_matrix p.1 * real_cast_bound_at_level p.2.1) + (tau_matrix p.1 * real_cast_bound_at_level p.2.1)ᵀ * real_cast_bound_at_level p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => p.2.2 - (2 : ℂ)⁻¹ •
      ((real_cast_bound_at_level p.2.1.toRows₂)ᵀ * (tau_matrix p.1 * real_cast_bound_at_level p.2.1) + (tau_matrix p.1 * real_cast_bound_at_level p.2.1)ᵀ * real_cast_bound_at_level p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem holds_block_matrix_decomposition_3 (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) : orbit_decomposition_axioms := by
  intro g r
  have h0 : ∀ T ∈ extended_siegel_domain g r, scaled_y0 (delta_i T) (abs_ev T) (at_5 T) = T := fun T hT => by
    have := additive_in_weights hT 0
    rw [add_zero, corner_pair, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ extended_siegel_domain g r, (at_5 T).IsSymm := fun T hT => (hT.1.submatrix _).add (half_transpose_product_is_symmetric _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, membership_positive_definite_iff hT, additive_in_weights hT⟩, fun τ hτ v s hs => ?_, den_det_invariance double_poly_map, matrix_content.1, matrix_content.2,
    continuous_triple_product, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := block_construction_inverse hτ v hs
    exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun γ hγ b c _ => action_preserves_structure choice_q_H_pi_bound double_poly_map hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (delta_i T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : is_product_function g r ℤ, ∀ i j, |(toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (omega_is_good γ₀.1) * abs_ev T) i j), fun i j => by
      simp only [map_to_real_x, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (double_poly_map g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((double_poly_map g r).1 ℚ).1 _).1 ((double_poly_map g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (g_inverse_lipschitz g r x)) (g_inverse_lipschitz g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [six_zero_instance, fromBlocks_2] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [six_zero_instance, fromBlocks_2] using k (.inr (.inl i)) (.inr (.inr j))]
  have idempotent_commutes_with_a := action_preserves_structure choice_q_H_pi_bound double_poly_map (τ := delta_i T) hT.2 (abs_ev T) (at_5 T) ((choice_q_H_pi_bound g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (choice_q_H_pi_bound _).1, ← (choice_q_H_pi_bound _).1] at idempotent_commutes_with_a
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := block_construction_inverse hr.1 (toR (omega_is_good γ₀.1) * abs_ev T + map_to_real_x (b.map Int.cast))
    (s := at_5 T + real_cast_bound_at_level (map_to_real_x s + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [idempotent_commutes_with_a]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [a_le_t_minus_invR_times_J_with_Q]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (b.map Int.cast)) (toR (omega_is_good γ₀.1) * abs_ev T) = B
  simp only [real_cast_bound_at_level, map_to_real_x, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end theta_series_lie_algebra.block_matrix_decomposition_2
