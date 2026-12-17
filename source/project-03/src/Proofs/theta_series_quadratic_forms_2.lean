import Proofs.phase_weighted_frame_product
import Proofs.matrix_quadratic_forms_5
import Proofs.matrix_analytic_derivative

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem option_element_satisfies_exp_growth_bound (t : Option (upper_triangle_indices g)) : exp_growth_bound_matrix_quadratic_forms (pair_product_from_option t) := by
  cases t with
  | none => exact option_elim_has_property (none : Option (Fin g))
  | some p =>
    intro x
    have h := bounded_matrix_quadratic_form_matrix_quadratic_forms_2 (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [pair_product_from_option, single_mulVec, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, Function.update_apply] using h

theorem theta_series_expansion_matrix_quadratic_forms_2 (a : V (Fin g)) (t : Option (upper_triangle_indices g)) : matrix_entry_with_option Ω a t =
    ∑' l, (t.elim 1 fun p => prepend_relation a l p.1.1 * prepend_relation a l p.1.2) * term Ω a l := by
  rw [matrix_entry_with_option, lattice_sum_formula]
  refine tsum_congr fun l => ?_
  cases t <;> simp [pair_product_from_option, prepend_relation]

theorem theta_series_none_equals_base (h : Ω.IsSymm) (a : V (Fin g)) : matrix_entry_with_option Ω a none = gaussian_lattice_product Ω a := by
  rw [theta_series_expansion_matrix_quadratic_forms_2, ← theta_at_none_equals_base h, basis_map_eq_lifted]
  rfl

theorem theta_series_lattice_shift_matrix_quadratic_forms_2 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (t : Option (upper_triangle_indices g)) :
    matrix_entry_with_option Ω (a + energy_vector l) t = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (energy_vector l)) * matrix_entry_with_option Ω a t := by
  rw [theta_series_expansion_matrix_quadratic_forms_2, theta_series_expansion_matrix_quadratic_forms_2, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => prepend_relation a n p.1.1 * prepend_relation a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : prepend_relation (a + energy_vector l) n = prepend_relation a (n + l.1) := by
    funext i; simp [prepend_relation, energy_vector]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + energy_vector l).1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (a + energy_vector l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (energy_vector l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, embed_real_to_complex_complex_exponential_fundamentals, energy_vector, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← complex_exp_add_complex_exponential_fundamentals, ← add_assoc, complex_exp_add_complex_exponential_fundamentals _ (2 * _),
    complex_exp_two_mul_integer, mul_one, add_left_comm]

theorem theta_series_norm_bound_matrix_quadratic_forms {R : ℕ} (hR : R ≠ 0) (h : imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) Ω) (a : V (Fin g))
    (t : Option (upper_triangle_indices g)) : ‖matrix_entry_with_option Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : good_bound_structure_ackermann_iterate_bounds_3 R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, imaginary_quadratic_form_matrix_quadratic_forms] using h1
  have h2 := k.product_of_shifted_vectors_bound (option_element_satisfies_exp_growth_bound t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [matrix_entry_with_option] using h2

theorem root_of_unity_order_bound_matrix_quadratic_forms (b : connected_decomposition_group_action (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [bilinear_form_evaluation_matrix_quadratic_forms, ex, ← exp_nat_mul, ← complex_exp_two_mul_integer (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)), ex]
  congr 1
  simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem twisted_eval_factors_as_scalar_times_none_theta (b : connected_decomposition_group_action (Fin g) M) :
    theta_series_zero_linear_term M Ω b = bilinear_form_evaluation_matrix_quadratic_forms b * truncation_submodule Ω (scaled_base_point b) none := by
  rw [basis_map_eq_lifted, theta_series_zero_linear_term, theta_series_with_shift_gaussian_theta_transformations_3, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = prepend_relation (scaled_base_point b) l := by
    funext j; simp [prepend_relation, scaled_base_point]
  simp only [e]
  rw [Option.elim_none, one_mul, bilinear_form_evaluation_matrix_quadratic_forms, term, ← complex_exp_add_complex_exponential_fundamentals, ex, mul_add, mul_add, add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem twisted_eval_symmetric_case (h : Ω.IsSymm) (b : connected_decomposition_group_action (Fin g) M) :
    theta_series_zero_linear_term M Ω b = bilinear_form_evaluation_matrix_quadratic_forms b * gaussian_lattice_product Ω (scaled_base_point b) := by
  rw [twisted_eval_factors_as_scalar_times_none_theta, theta_at_none_equals_base h]

private theorem eisenstein_series_derivative_formula (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) (p : upper_triangle_indices g) :
    theta_derivative_in_modular_direction M Ω b p = bilinear_form_evaluation_matrix_quadratic_forms b * matrix_entry_with_option Ω (scaled_base_point b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ symmetric_single_entry_matrix p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [symmetric_single_entry_matrix, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((has_deriv_at_matrix_deformation h.2 (symmetric_single_entry_matrix p) (scaled_base_point b)).const_mul (bilinear_form_evaluation_matrix_quadratic_forms b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [theta_derivative_in_modular_direction, twisted_eval_factors_as_scalar_times_none_theta, h1, theta_series_expansion_matrix_quadratic_forms_2, Option.elim_some]
  field_simp

theorem frame_measure_product_factorization (h : symmetric_positive_definite_imaginary Ω) (f : Frame g M) :
    extended_frame_determinant M Ω f = (∏ i, bilinear_form_evaluation_matrix_quadratic_forms (f i)) * determinant_of_option_matrix Ω fun i => scaled_base_point (f i) := by
  rw [extended_frame_determinant, determinant_of_option_matrix, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [twisted_eval_symmetric_case h.1, theta_series_none_equals_base h.1]
  | some p => simp [eisenstein_series_derivative_formula h]

end matrix_quadratic_forms
