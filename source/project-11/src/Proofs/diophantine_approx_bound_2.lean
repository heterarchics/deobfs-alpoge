import Proofs.diophantine_approximation_abstract
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
def helper_composition_with_zero_function (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn C₇ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => iteration_complexity_parameter (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn) C₃ C₇ (fun _ _ _ => 0) w_complexity n (n + 1) d t

theorem diophantine_approximation_bound_polynomial_system_degree_bounds {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ
    → ℕ}
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3) (hE : abstract_diophantine_with_growth_statement)
    (h1 : diophantine_approximation_existence_polynomial_system_degree_bounds) (h3 : log_product_bound_property C₃) (he : lattice_reduction_bound_property aux_param_fn) (hcb :
        determinant_multiplicative_property) (hdm : determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (hdu : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (hw : minor_orthogonality_existence) (h7 : span_equality_bound C₇) (r_exists :
        submodule_dimension_bound_height_and_lattice_definitions) (hn : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2)
    (hs : scaling_existence_polynomial_system_degree_bounds Cₛ) (hp : integral_scaling_existence_polynomial_system_degree_bounds
        w_complexity) : uniform_separate_height_bound (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity) four_pow_n_times_n_n_plus_one :=
  hE _ C₃ C₇ Cₛ w_complexity h1 h3 h7 r_exists hn hs hp (hG good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn hH h3 he hcb hdm hdu hw)

theorem max_bound_preservation {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : uniform_separate_height_bound A B)
    (hF : height_axioms_conjunction_height_and_lattice_definitions) : uniform_height_bound_height_and_lattice_definitions_2 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T h_infinite_place main_upper_bound_expression h_extra_hypothesis_2
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have l_pos : 0 ≤ sup_height_over_rows L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have monomial_in_a : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have h_abs_m_bound : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + sup_height_over_rows L ≤ height_bound_with_discriminant_height_and_lattice_definitions L := by unfold height_bound_with_discriminant_height_and_lattice_definitions; linarith
  have norm_le_one_2 : 0 ≤ height_bound_with_discriminant_height_and_lattice_definitions L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 h_choose_4 => hy y hy0 ?_) ?_ T h_infinite_place main_upper_bound_expression h_extra_hypothesis_2
  · calc degree_weight_finsupp y ≤ (B n : ℝ) * (1 + sup_height_over_rows L) := h_choose_4
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions L :=
        mul_le_mul h_abs_m_bound hh (by linarith) (hB0.trans h_abs_m_bound)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right monomial_in_a norm_le_one_2) hA

theorem combined_approximation_bound_polynomial_system_degree_bounds {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ → ℕ}
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3) (hE : abstract_diophantine_with_growth_statement)
    (h1 : diophantine_approximation_existence_polynomial_system_degree_bounds) (h3 : log_product_bound_property C₃) (he : lattice_reduction_bound_property aux_param_fn) (hcb :
        determinant_multiplicative_property) (hdm : determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (hdu : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (hw : minor_orthogonality_existence) (h7 : span_equality_bound C₇) (r_exists :
        submodule_dimension_bound_height_and_lattice_definitions) (hn : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2)
    (hs : scaling_existence_polynomial_system_degree_bounds Cₛ) (hp : integral_scaling_existence_polynomial_system_degree_bounds w_complexity) (hF : height_axioms_conjunction_height_and_lattice_definitions) :
    uniform_height_bound_height_and_lattice_definitions_2 fun n R d t => max (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity n R d t) (four_pow_n_times_n_n_plus_one n) :=
  max_bound_preservation
    (diophantine_approximation_bound_polynomial_system_degree_bounds hH hG hE h1 h3 he hcb hdm hdu hw h7 r_exists hn hs hp) hF

theorem refined_approximation_bound {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ → ℕ}
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3) (hE : abstract_diophantine_with_nonrepresentability)
    (h1 : diophantine_approximation_existence_polynomial_system_degree_bounds) (h3 : log_product_bound_property C₃) (he : lattice_reduction_bound_property aux_param_fn) (hcb :
        determinant_multiplicative_property) (hdm : determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (hdu : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (hw : minor_orthogonality_existence) (h7 : span_equality_bound C₇) (hp :
        integral_scaling_existence_polynomial_system_degree_bounds w_complexity)
    (hsub : number_field_submodule_nonrepresentability) : uniform_height_bound_height_and_lattice_definitions_3 (helper_composition_with_zero_function good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ w_complexity) :=
  hE _ C₃ C₇ w_complexity h1 h3 h7 hp (hG good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn hH h3 he hcb hdm hdu hw) hsub

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
