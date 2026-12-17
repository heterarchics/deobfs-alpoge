import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def diophantine_approximation_step_height_bound_framework_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, log_house (G.coeff i) ≤ B) → b ≠ 0 → eval_two_var_poly G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      eval_two_var_poly (eval_succ_poly (j : 𝓞 F) G) num den ≠ 0 ∧ eval_two_var_poly (eval_succ_poly (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, log_house ((eval_succ_poly (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, diophantine_approximation_height_bounds.ht ((a : F) / b) - finrank ℚ F * discr_log_bound_height_bound_monomial_system F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      log_house num ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F + Real.log (finrank ℚ F + q + 1) ∧
      log_house den ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F

def b_zout_identity_for_homogeneous : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → eval_two_var_poly G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, log_house (G.coeff i) ≤ B') →
    ∃ (h_delta_3 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_delta_3 ≠ 0 ∧
      u * dehomogenize_mvpoly G + w * Polynomial.derivative (dehomogenize_mvpoly G) = Polynomial.C h_delta_3 ∧
      log_house h_delta_3 ≤ 8 * q ^ 2 * (B' + 1)

def existence_of_good_record : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, log_house (G.coeff i) ≤ B) → b ≠ 0 → eval_two_var_poly G a b ≠ 0 → ∃ R : number_field_data_structure_height_bound_framework_4 F r, R.good_function_structure_probabilistic_independence_bounds q G a b B

def polynomial_relations_hold : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : number_field_data_structure_height_bound_framework_4 F r), R.good_function_structure_probabilistic_independence_bounds q G a b B →
    ∀ i, eval (R.ratio_map G K') (constraint_vector (𝓞 F) r K' (R.submodule_x G) R.integer_val R.total_complexity_bound R.height_component i) = 0

def coeff_extraction_log_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : number_field_data_structure_height_bound_framework_4 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.good_function_structure_probabilistic_independence_bounds q G a b B →
  (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
    (∀ i, log_house ((R.submodule_x G).coeff i) ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)) ∧
    r * negation_vector R.integer_val ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    negation_vector R.total_complexity_bound ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    negation_vector R.height_component ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    log_house (R.scaled_evaluation_product_approximation_structure_definitions G) ≤ combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    R.num ≠ 0 ∧ R.scaled_evaluation_product_approximation_structure_definitions G ≠ 0 ∧
    log_house R.num ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    log_house R.den ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    finrank ℚ F * (diophantine_approximation_height_bounds.ht ((a : F) / b) - combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)) ≤
      negation_vector (Algebra.norm ℤ R.num)

def auxiliary_degree_bound_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : number_field_data_structure_height_bound_framework_4 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.good_function_structure_probabilistic_independence_bounds q G a b B →
  (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
    0 ≤ place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F ∧
    place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F ≤
      q * diophantine_approximation_height_bounds.ht ((a : F) / b) + combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B) ∧
    log_house R.beta ≤ (q * diophantine_approximation_height_bounds.ht ((a : F) / b) - place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F +
      combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)) / r ∧
    log_house (R.gen_element_of_index_schanuel_main_existence G * R.zeta ^ r) ≤
      place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F + combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)

def auxiliary_norm_lower_bound_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : number_field_data_structure_height_bound_framework_4 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.good_function_structure_probabilistic_independence_bounds q G a b B →
  (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
    finrank ℚ F * (K' * (diophantine_approximation_height_bounds.ht ((a : F) / b) - combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)) +
      (1 - 2 / (r : ℝ)) * (place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / finrank ℚ F) - height_sum_def q G a b -
      combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r * (discr_log_bound_height_bound_monomial_system F + B)) ≤ negation_vector (Algebra.norm ℤ (R.num ^ K' * R.power_param))

def auxiliary_coefficient_bound_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : number_field_data_structure_height_bound_framework_4 F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.good_function_structure_probabilistic_independence_bounds q G a b B →
  (combined_degree_bound_root_height_bounds_3 (finrank ℚ F) q r : ℝ) * (discr_log_bound_height_bound_monomial_system F + B) ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) →
    ∀ x, log_house (R.ratio_map G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * diophantine_approximation_height_bounds.ht ((a : F) / b)

def number_field_log_height_bounds : Prop :=
  auxiliary_approximation_existence_height_bound_framework_4 → height_lower_bound_from_upper_height_bound_framework_4 → infinite_place_poly_bounds → shear_polynomial_properties → substituted_coefficient_height_bound → height_axiom_system_algebraic_height_and_house_bound → diophantine_approximation_step_height_bound_framework_4
def map_discriminant_log_house : Prop := reversal_coefficient_formula → reversal_degree_separability → bezout_identity_for_separable_polynomial → b_zout_identity_for_homogeneous
def shift_height_log_bounds : Prop := diophantine_approximation_step_height_bound_framework_4 → b_zout_identity_for_homogeneous → shear_polynomial_properties → substitution_preserves_squarefree → evaluation_height_invariance → evaluation_height_substitution_invariance →
  root_of_unity_approximation → height_one_prime_valuations → matrix_split_data → bezout_coefficient_bound_algebraic_height_and_house_bound → existence_of_good_record
def lattice_count_bound : Prop := bivariate_house_mahler_bounds → height_axiom_system_algebraic_height_and_house_bound → auxiliary_degree_bound_prop
def height_place_norm_bounds : Prop := height_axiom_system_algebraic_height_and_house_bound → auxiliary_norm_lower_bound_prop
def main_hypotheses_bundle_six_prop : Prop := bivariate_house_mahler_bounds → height_axiom_system_algebraic_height_and_house_bound → auxiliary_coefficient_bound_prop

end bounded_height_framework.height_bound_framework
