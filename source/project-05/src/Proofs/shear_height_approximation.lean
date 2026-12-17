import Proofs.poly_height_lower_bound
import Proofs.algebraic_height_house_bound_3

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def eval_succ_poly {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def combined_degree_bound_root_height_bounds_3 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + coefficient_bound_formula d

structure number_field_data_structure_height_bound_framework_4 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  integer_val : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  total_complexity_bound : ℤ
  lower_step_map : 𝓞 F
  var_index_type_constructors_2_3 : 𝓞 F
  var_index_type_constructors_2_4 : 𝓞 F
  height_component : ℤ
  coefficient_bound_C : 𝓞 F
  poly_ring_elem : Polynomial (𝓞 F)
  poly_field : Polynomial (𝓞 F)

namespace number_field_data_structure_height_bound_framework_4
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def submodule_x (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := eval_succ_poly (R.shift : 𝓞 F) G

def gen_element_of_index_schanuel_main_existence (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := eval_two_var_poly (R.submodule_x G) R.num R.den

def power_param (R : number_field_data_structure_height_bound_framework_4 F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure good_function_structure_probabilistic_independence_bounds (R : number_field_data_structure_height_bound_framework_4 F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  spec_map_stalk_compatibility : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  of_target : R.zeta * R.beta = R.integer_val
  split : (R.total_complexity_bound : 𝓞 F) * R.gen_element_of_index_schanuel_main_existence G = (∏ j, R.part j ^ ex r j) * R.lower_step_map
  bezout_identity_for_norm_derivative : R.var_index_type_constructors_2_3 * R.num + R.var_index_type_constructors_2_4 * R.den = R.height_component
  abbrev_polynomial_in_X : R.poly_ring_elem * dehomogenize_mvpoly (R.submodule_x G) + R.poly_field * Polynomial.derivative (dehomogenize_mvpoly (R.submodule_x G)) =
    Polynomial.C R.coefficient_bound_C
  positive_det_nonzero_entry : R.den ≠ 0
  nonzero_iff_nonvanishing : R.gen_element_of_index_schanuel_main_existence G ≠ 0
  nonzero_bounds : R.integer_val ≠ 0 ∧ R.total_complexity_bound ≠ 0 ∧ R.height_component ≠ 0 ∧ R.coefficient_bound_C ≠ 0
  aeval_lead_nonzero_alt : eval_two_var_poly (R.submodule_x G) 0 1 ≠ 0
  double_variable_polynomial_map : (R.submodule_x G).IsHomogeneous q
  coeff : ∀ i, log_house ((R.submodule_x G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  coeff_log_bound : log_house R.coefficient_bound_C ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  h_place_bound_3 : ∀ w : InfinitePlace F, diophantine_approximation_height_bounds.ht ((a : F) / b) - Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  log_house_bound_10 : log_house R.num ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F + Real.log (Module.finrank ℚ F + q + 1)
  h_log_house_bound_8 : log_house R.den ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F
  log_norm_bound_2 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  valuation_map_algebra_map : Real.log |(R.integer_val : ℝ)| ≤ Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  h_log_house_bound_6 : log_house (R.gen_element_of_index_schanuel_main_existence G * R.zeta ^ r) ≤ place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / Module.finrank ℚ F + r * discr_log_bound_height_bound_monomial_system F
  log_house_bound_18 : log_house R.beta ≤ (log_house (R.gen_element_of_index_schanuel_main_existence G) - place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  complexity_log_bound : Real.log |(R.total_complexity_bound : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  bound_on_coefficients : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    log_house (∏ j, R.part j ^ k j) ≤ log_house (R.gen_element_of_index_schanuel_main_existence G) + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F
  height_ineq : (1 - 2 / (r : ℝ)) * place_weight_place_norm_weight_bound (R.gen_element_of_index_schanuel_main_existence G) - ideal_log_norm_sum (Ideal.span {R.gen_element_of_index_schanuel_main_existence G}) ≤ place_weight_place_norm_weight_bound R.power_param
  radical : ideal_log_norm_sum (Ideal.span {R.gen_element_of_index_schanuel_main_existence G}) ≤
    Module.finrank ℚ F * height_sum_def q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  h_log_bound_9 : Real.log |(R.height_component : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + coefficient_bound_formula (Module.finrank ℚ F) * discr_log_bound_height_bound_monomial_system F
  log_house_bound_17 : log_house R.var_index_type_constructors_2_3 ≤ Module.finrank ℚ F * log_house R.den + coefficient_bound_formula (Module.finrank ℚ F) * discr_log_bound_height_bound_monomial_system F

def ratio_map (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : move_type r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.gen_element_of_index_schanuel_main_existence G * R.zeta ^ r, R.zeta, R.lower_step_map, R.num ^ K' * R.power_param, R.var_index_type_constructors_2_3,
    R.var_index_type_constructors_2_4] R.part

def scaled_evaluation_product_approximation_structure_definitions (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := eval_two_var_poly (R.submodule_x G) 0 1 * R.coefficient_bound_C

end number_field_data_structure_height_bound_framework_4

end bounded_height_framework.height_bound_framework
