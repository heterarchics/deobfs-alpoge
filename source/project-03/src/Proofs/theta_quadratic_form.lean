import Proofs.matrix_analytic_derivative
import Proofs.gauss_jacobi_column_update

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def equiv_update_at_index (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem quadratic_form_expansion_single_update (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem bilinear_form_with_modified_matrix (h : symmetric_positive_definite_imaginary W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ gauss_jacobi_update_col i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := diagonal_entry_nonzero_matrix_quadratic_forms h i
  have e : gauss_jacobi_update_col i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [inverse_matrix_matvec_entry]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem theta_series_decomposition_matrix_quadratic_forms_2 (h : symmetric_positive_definite_imaginary W) (i : ν) (z : ν → ℂ) : scaled_width_nnreal W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (summable_gaussian_decay.mul_left _) fun l => gaussian_quadratic_form_bound (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [scaled_width_nnreal, ← (equiv_update_at_index i).tsum_eq]
  refine ((equiv_update_at_index i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((equiv_update_at_index i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [equiv_update_at_index, m.2]
    · simp [equiv_update_at_index, hj]
  simp only [Function.comp_apply, e]
  rw [quadratic_form_expansion_single_update h.1, complex_exp_add_complex_exponential_fundamentals, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem theta_function_transformation_law_matrix_quadratic_forms_2 (h : symmetric_positive_definite_imaginary W) (i : ν) (z : ν → ℂ) : scaled_width_nnreal W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * scaled_width_nnreal (matrix_invert_step i W) (gauss_jacobi_update_col i W *ᵥ z) := by
  have h0 := diagonal_entry_nonzero_matrix_quadratic_forms h i
  rw [theta_series_decomposition_matrix_quadratic_forms_2 h i, theta_series_decomposition_matrix_quadratic_forms_2 (schur_complement_preserves_property h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrix_invert_step i W *ᵥ x = gauss_jacobi_update_col i W *ᵥ W *ᵥ x := by
    have e := schur_complement_matvec_update W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, inverse_matrix_matvec_entry]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrix_invert_step i W i i = -1 / W i i := by simp [matrix_invert_step]
  have eval_rename_sum_inr_eq_aeval_map : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have bounded_rational_projection_from_linear_map : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ gauss_jacobi_update_col i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [bilinear_form_with_modified_matrix h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, eval_rename_sum_inr_eq_aeval_map, ← mulVec_smul, ← mulVec_add, inverse_matrix_matvec_entry, inverse_matrix_matvec_entry,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have bounded_height_and_index_main_implication := congrArg ex bounded_rational_projection_from_linear_map
  rw [complex_exp_add_complex_exponential_fundamentals, complex_exp_add_complex_exponential_fundamentals] at bounded_height_and_index_main_implication
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * bounded_height_and_index_main_implication

theorem automorphic_factor_for_theta (h : symmetric_positive_definite_imaginary W) (i : ν) :
    (coordinate_swap_linear_equiv i).interchange_condition W (matrix_invert_step i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := diagonal_entry_nonzero_matrix_quadratic_forms h i
  refine ⟨one_div_ne_zero ?_, ⟨gauss_jacobi_update_col i W, ?_, schur_complement_quadratic_form_commutes h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [inverse_matrix_det_formula, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : scaled_lattice_vector_matrix_quadratic_forms_2 2 (coordinate_swap_linear_equiv i).pair_of_fin2 = 0 := by
      rw [show (coordinate_swap_linear_equiv i).pair_of_fin2 = 0 from rfl]
      ext j <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector]
    have e1 : embed_real_to_complex_complex_exponential_fundamentals ((coordinate_swap_linear_equiv i).map a).1 = embed_real_to_complex_complex_exponential_fundamentals a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((coordinate_swap_linear_equiv i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [embed_real_to_complex_complex_exponential_fundamentals]
      · simp [embed_real_to_complex_complex_exponential_fundamentals, hj]
    have e2 : embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform W a + -(affine_transform W a i ^ 2 / W i i) =
        embed_real_to_complex_complex_exponential_fundamentals ((coordinate_swap_linear_equiv i).map a).1 ⬝ᵥ gauss_jacobi_update_col i W *ᵥ affine_transform W a := by
      have eval_rename_sum_inr_eq_aeval_map : affine_transform W a i = (W *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1) i + a.2 i := rfl
      rw [bilinear_form_with_modified_matrix h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, eval_rename_sum_inr_eq_aeval_map, embed_real_to_complex_complex_exponential_fundamentals, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, alg_ev_map, add_zero, gaussian_lattice_product, gaussian_lattice_product, schur_complement_quadratic_form_commutes h, theta_function_transformation_law_matrix_quadratic_forms_2 h i, ← e2, complex_exp_add_complex_exponential_fundamentals]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, complex_exp_at_zero_equals_one]
    ring

end matrix_quadratic_forms
