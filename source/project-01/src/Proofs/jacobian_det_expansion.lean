import Proofs.theta_series_isogeny

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g} {s : isogeny_structure g M} {c d : ℂ}

private theorem option_matrix_det_equals_original (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem isogeny_structure.related_by_block_matrix.pullback_section_to_ring (h : s.related_by_block_matrix c d P Q) (r : doubled_state_space g M) (e : Bool) :
    derivative_coefficient_map M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.row_at_label Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem isogeny_structure.related_by_block_matrix.extended_siegel_domain (h : s.related_by_block_matrix c d P Q) (f : extended_index_type_matrix_quadratic_forms_3 g → doubled_state_space g M) :
    jacobian_determinant_matrix_quadratic_forms M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.row_at_label Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, morphism_evaluation_at_points⟩, h⟩ := h
  have e : (of fun i => derivative_coefficient_map M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.row_at_label Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have det_bound_divisibility : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, morphism_evaluation_at_points]
    ring
  rw [jacobian_determinant_matrix_quadratic_forms, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, det_bound_divisibility]
  ring

theorem isogeny_structure.related_by_block_matrix.lead_from_matrix (h : s.related_by_block_matrix c d P Q) (f : Option (Fin g) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    det_option_matrix M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.row_at_label Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => derivative_coefficient_map M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.row_at_label Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.row_at_label Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [isogeny_structure.row_at_label, derivative_coefficient_map]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [det_option_matrix, e, det_smul, det_mul, option_matrix_det_equals_original, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem all_left_implies_zero {f : extended_index_type_matrix_quadratic_forms_3 g → doubled_state_space g M} (h : ∀ i, ¬ (f i).isRight) (P : matrix_vector_pair g) :
    jacobian_determinant_matrix_quadratic_forms M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [derivative_coefficient_map, h i]

end matrix_quadratic_forms_2
