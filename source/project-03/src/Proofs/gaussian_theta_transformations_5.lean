import Proofs.theta_series_quadratic_forms_3
import Proofs.factorial_pi_bound

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g N : ℕ}

private theorem monomial_decompose_single {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (prepend_relation b l ⬝ᵥ affine_transform Ω a)) * term Ω b l =
      ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, symmetric_term_factorization h.1, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, neg_add_cancel, complex_exp_at_zero_equals_one, one_mul]

private theorem gaussian_sum_inr_inl_true {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (b : connected_decomposition_group_action (Fin g) N) :
    derivative_coefficient_map N (Ω, affine_transform Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * bilinear_form_evaluation_matrix_quadratic_forms b * build_frame N Ω a b none := by
  simp only [theta_inr_evaluation (P := (Ω, affine_transform Ω a)) h, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms, basis_expansion_function, monomial_decompose_single h, build_frame,
    of_apply, basis_map_eq_lifted, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem gaussian_sum_inr_inr_j {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) (b : connected_decomposition_group_action (Fin g) N)
    (j : Fin g) : derivative_coefficient_map N (Ω, affine_transform Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * bilinear_form_evaluation_matrix_quadratic_forms b * (build_frame N Ω a b (some j) - a.1 j * build_frame N Ω a b none) := by
  have e : ∑' l, prepend_relation (scaled_base_point b) l j * term Ω (a + scaled_base_point b) l =
      truncation_submodule Ω (a + scaled_base_point b) (some j) - a.1 j * truncation_submodule Ω (a + scaled_base_point b) none := by
    rw [basis_map_eq_lifted, basis_map_eq_lifted, ← tsum_mul_left, ← (summable_linear_times_theta h.2 _ _).of_norm.tsum_sub
      ((summable_linear_times_theta h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [prepend_relation, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [theta_inr_evaluation (P := (Ω, affine_transform Ω a)) h, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms, basis_expansion_function, monomial_decompose_single h, build_frame,
    of_apply, ite_true, mul_left_comm (prepend_relation _ _ _), tsum_mul_left, e]
  ring

theorem gaussian_sum_product_formula {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : connected_decomposition_group_action (Fin g) N, theta_series_with_shift_gaussian_theta_transformations_3 N Ω (affine_transform Ω a) b = d * bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den N Ω a b) ∧
      ∀ f, det_option_matrix N f (Ω, affine_transform Ω a) = d ^ (g + 1) * (∏ i, bilinear_form_evaluation_matrix_quadratic_forms (f i)) * base_to_add_hom N Ω a f := by
  refine ⟨ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [complex_exp_norm_complex_exponential_fundamentals, affine_transform, dotProduct_add, real_to_complex_dot_product, neg_im, add_im, ofReal_im, add_zero, dot_product_imaginary_part,
      matrix_imaginary_part_map, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact gaussian_sum_inr_inl_true h a b
  · rw [det_option_matrix, base_to_add_hom, show ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) ^ (g + 1) * ∏ i, bilinear_form_evaluation_matrix_quadratic_forms (f i) =
      ∏ i, ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) * bilinear_form_evaluation_matrix_quadratic_forms (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [lift_to_away_den] using gaussian_sum_inr_inl_true h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, gaussian_sum_inr_inr_j h]
      ring

theorem gaussian_sum_lower_bound_matrix_quadratic_forms (hN : 2 * def_factorial_power_bound g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : matrix_vector_pair g, witt_polynomial_data P.1 →
      ∃ f, c * Real.exp (-(r * trace_imaginary P.1)) ≤ ‖det_option_matrix N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < def_factorial_power_bound g := by
    unfold def_factorial_power_bound
    positivity
  have hN' : 2 * (def_factorial_power_bound g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (factorial_pi_inequality g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.symm_implies.lift_equiv_from_images
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := gaussian_sum_product_formula (N := N) hP.symm_implies a
  obtain ⟨f, hf⟩ := hP.lattice_point_existence_with_exponential_bound (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖det_option_matrix N f P‖ = ‖d‖ ^ (g + 1) * ‖theta_determinant P.1 fun i => a + scaled_base_point (f i)‖ := by
    have e₁ : base_to_add_hom N P.1 a f = (∏ i, ex (sym (scaled_base_point (f i)) a)) * theta_determinant P.1 fun i => a + scaled_base_point (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, affine_transform P.1 a) by rw [← hE, ha], hd, e₁]
    simp [bilinear_form_evaluation_matrix_quadratic_forms, real_to_complex_dot_product, complex_exp_norm_complex_exponential_fundamentals]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end matrix_quadratic_forms
