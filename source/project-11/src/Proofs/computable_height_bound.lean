import Proofs.diophantine_approx_bound_2
import Proofs.combined_bound_composition
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
variable {good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ aux_param_fn C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w_complexity : ℕ → ℕ}

def computable_five_argument_composition : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => shifted_bound_function_height_and_lattice_definitions (combined_bound_function_height_and_lattice_definitions B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2)

theorem four_pow_n_times_n_n_plus_one_computable : Computable four_pow_n_times_n_n_plus_one :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_pow_bounded_height_framework (computable_const_nat_bounded_height_framework 4) Computable.id) Computable.id) (computable_add_bounded_height_framework Computable.id (computable_const_nat_bounded_height_framework 1))

theorem computable_height_bound_exists_fifteen_hypotheses
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_3 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_5 : Computable w_complexity)
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3) (hE : abstract_diophantine_with_growth_statement)
    (h1 : diophantine_approximation_existence_polynomial_system_degree_bounds) (h3 : log_product_bound_property C₃) (he : lattice_reduction_bound_property aux_param_fn) (hcb :
        determinant_multiplicative_property) (hdm : determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (hdu : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (hw : minor_orthogonality_existence) (h7 : span_equality_bound C₇) (r_exists :
        submodule_dimension_bound_height_and_lattice_definitions) (hn : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2)
    (hs : scaling_existence_polynomial_system_degree_bounds Cₛ) (hp : integral_scaling_existence_polynomial_system_degree_bounds w_complexity) : computable_height_bound_exists_height_and_lattice_definitions_2 :=
  ⟨fun p => composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity p.1 p.2.1 p.2.2.1 p.2.2.2, four_pow_n_times_n_n_plus_one,
    computable_composition_seven h_good_element c₃ h_computable_3 c7_nonneg computable_cs h_computable_5 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    four_pow_n_times_n_n_plus_one_computable, diophantine_approximation_bound_polynomial_system_degree_bounds hH hG hE h1 h3 he hcb hdm hdu hw h7 r_exists hn hs hp⟩

theorem computable_height_bound_sixteen_hypotheses
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_3 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (computable_cs : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_5 : Computable w_complexity)
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3) (hE : abstract_diophantine_with_growth_statement)
    (h1 : diophantine_approximation_existence_polynomial_system_degree_bounds) (h3 : log_product_bound_property C₃) (he : lattice_reduction_bound_property aux_param_fn) (hcb :
        determinant_multiplicative_property) (hdm : determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (hdu : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (hw : minor_orthogonality_existence) (h7 : span_equality_bound C₇) (r_exists :
        submodule_dimension_bound_height_and_lattice_definitions) (hn : orthogonal_vector_height_bound_polynomial_system_degree_bounds_2)
    (hs : scaling_existence_polynomial_system_degree_bounds Cₛ) (hp : integral_scaling_existence_polynomial_system_degree_bounds w_complexity) (hF :
        height_axioms_conjunction_height_and_lattice_definitions) : computable_height_bound_height_and_lattice_definitions_2 :=
  ⟨fun p => max (composite_function_stage1 good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ Cₛ w_complexity p.1 p.2.1 p.2.2.1 p.2.2.2) (four_pow_n_times_n_n_plus_one p.1),
    Primrec.nat_max.to_comp.comp
      (computable_composition_seven h_good_element c₃ h_computable_3 c7_nonneg computable_cs h_computable_5 Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (four_pow_n_times_n_n_plus_one_computable.comp Computable.fst),
    combined_approximation_bound_polynomial_system_degree_bounds hH hG hE h1 h3 he hcb hdm hdu hw h7 r_exists hn hs hp hF⟩

theorem computable_uniform_height_bound_without_cs
    (h_good_element : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => good_element_condition_valuation_integrality_spectral_2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_3 : Computable fun p : ℕ × ℕ × ℕ => aux_param_fn p.1 p.2.1 p.2.2)
    (c7_nonneg : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (h_computable_5 : Computable w_complexity)
    (hH : main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2) (hG : abstract_diophantine_approximation_statement_polynomial_system_degree_bounds_3) (hE : abstract_diophantine_with_nonrepresentability)
    (h1 : diophantine_approximation_existence_polynomial_system_degree_bounds) (h3 : log_product_bound_property C₃) (he : lattice_reduction_bound_property aux_param_fn) (hcb :
        determinant_multiplicative_property) (hdm : determinant_valuation_bound_polynomial_system_degree_bounds_2)
    (hdu : determinant_ultrametric_bound_polynomial_system_degree_bounds_2) (hw : minor_orthogonality_existence) (h7 : span_equality_bound C₇) (hp :
        integral_scaling_existence_polynomial_system_degree_bounds w_complexity)
    (hsub : number_field_submodule_nonrepresentability) : computable_uniform_height_bound_exists :=
  ⟨fun p => helper_composition_with_zero_function good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn C₇ w_complexity p.1 p.2.1 p.2.2,
    computable_composition_seven (Cₛ := fun _ _ _ => 0) h_good_element c₃ h_computable_3 c7_nonneg (Computable.const 0) h_computable_5 Computable.fst
      (computable_add_bounded_height_framework Computable.fst (computable_const_nat_bounded_height_framework 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
          Computable.snd),
    refined_approximation_bound hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
