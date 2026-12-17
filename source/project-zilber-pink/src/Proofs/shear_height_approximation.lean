import Proofs.poly_height_lower_bound
import Proofs.algebraic_height_house_bound_3

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_framework
open MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.F
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def apply_equiv_x {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def combined_degree_bound_root_height_bounds_3 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + base_degree_bound_algebraic_height_and_house_bound d

structure number_field_data_structure_height_bound_framework_4 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  integer_val : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  total_complexity_bound : ℤ
  def_complement_element : 𝓞 F
  eta_index : 𝓞 F
  theta_index : 𝓞 F
  height_component : ℤ
  coefficient_bound_C : 𝓞 F
  poly_ring_elem : Polynomial (𝓞 F)
  poly_field : Polynomial (𝓞 F)

namespace number_field_data_structure_height_bound_framework_4
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def four_point_cayley_matrix (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := apply_equiv_x (R.shift : 𝓞 F) G

def tensor_table_evaluate (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := eval_two_var_poly (R.four_point_cayley_matrix G) R.num R.den

def power_param (R : number_field_data_structure_height_bound_framework_4 F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure good_function_structure_probabilistic_independence_bounds (R : number_field_data_structure_height_bound_framework_4 F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  spec_map_stalk_compatibility : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  Z_satisfies_relation : R.zeta * R.beta = R.integer_val
  split : (R.total_complexity_bound : 𝓞 F) * R.tensor_table_evaluate G = (∏ j, R.part j ^ ex r j) * R.def_complement_element
  bezout_identity_for_norm_derivative : R.eta_index * R.num + R.theta_index * R.den = R.height_component
  p_adic_norm_bound : R.poly_ring_elem * dehomogenize_mvpoly (R.four_point_cayley_matrix G) + R.poly_field * Polynomial.derivative (dehomogenize_mvpoly (R.four_point_cayley_matrix G)) =
    Polynomial.C R.coefficient_bound_C
  positive_det_nonzero_entry : R.den ≠ 0
  nonzero_iff_nonvanishing : R.tensor_table_evaluate G ≠ 0
  nonzero_bounds : R.integer_val ≠ 0 ∧ R.total_complexity_bound ≠ 0 ∧ R.height_component ≠ 0 ∧ R.coefficient_bound_C ≠ 0
  aeval_lead_nonzero_alt : eval_two_var_poly (R.four_point_cayley_matrix G) 0 1 ≠ 0
  of_constant_weight : (R.four_point_cayley_matrix G).IsHomogeneous q
  coeff : ∀ i, log_house ((R.four_point_cayley_matrix G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  coeff_log_bound : log_house R.coefficient_bound_C ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  h_place_bound_3 : ∀ w : InfinitePlace F, diophantine_approximation_height_bounds.ht ((a : F) / b) - Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  log_house_bound_5 : log_house R.num ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F + Real.log (Module.finrank ℚ F + q + 1)
  h_log_house_bound_3 : log_house R.den ≤ diophantine_approximation_height_bounds.ht ((a : F) / b) + discr_log_bound_height_bound_monomial_system F
  log_norm_bound_2 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  valuation_map_algebra_map : Real.log |(R.integer_val : ℝ)| ≤ Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  h_log_house_bound : log_house (R.tensor_table_evaluate G * R.zeta ^ r) ≤ local_height_weight (R.tensor_table_evaluate G) / Module.finrank ℚ F + r * discr_log_bound_height_bound_monomial_system F
  log_house_bound_13 : log_house R.beta ≤ (log_house (R.tensor_table_evaluate G) - local_height_weight (R.tensor_table_evaluate G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  complexity_log_bound : Real.log |(R.total_complexity_bound : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * discr_log_bound_height_bound_monomial_system F
  bound_on_coefficients : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    log_house (∏ j, R.part j ^ k j) ≤ log_house (R.tensor_table_evaluate G) + (r : ℝ) ^ 4 * discr_log_bound_height_bound_monomial_system F
  height_ineq : (1 - 2 / (r : ℝ)) * local_height_weight (R.tensor_table_evaluate G) - ideal_log_norm_sum (Ideal.span {R.tensor_table_evaluate G}) ≤ local_height_weight R.power_param
  radical : ideal_log_norm_sum (Ideal.span {R.tensor_table_evaluate G}) ≤
    Module.finrank ℚ F * height_sum_def q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  h_log_bound_8 : Real.log |(R.height_component : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + base_degree_bound_algebraic_height_and_house_bound (Module.finrank ℚ F) * discr_log_bound_height_bound_monomial_system F
  log_house_bound_10 : log_house R.eta_index ≤ Module.finrank ℚ F * log_house R.den + base_degree_bound_algebraic_height_and_house_bound (Module.finrank ℚ F) * discr_log_bound_height_bound_monomial_system F

def cone_target_map (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : move_type r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.tensor_table_evaluate G * R.zeta ^ r, R.zeta, R.def_complement_element, R.num ^ K' * R.power_param, R.eta_index,
    R.theta_index] R.part

def scaled_evaluation_product_approximation_structure_definitions (R : number_field_data_structure_height_bound_framework_4 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := eval_two_var_poly (R.four_point_cayley_matrix G) 0 1 * R.coefficient_bound_C

end number_field_data_structure_height_bound_framework_4

end bounded_height_framework.height_bound_framework
