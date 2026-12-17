import Mathlib
import Proofs.weierstrass_curve_points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M

open MvPolynomial

noncomputable section

def sl3_matrix_from_parameters {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def sl3_matrix_instance : Matrix (Fin 3) (Fin 3) (mv_poly_fin5 k) := sl3_matrix_from_parameters (x1_2 k) (discriminant_coeff k)

def V : Fin 3 → Derivation k (mv_poly_fin5 k) (mv_poly_fin5 k) := ![e k, h k, d_dx2 k]

def variable_index_map_matrix_derivation_solution : Fin 3 → Fin 5 := ![2, 3, 4]

def derivation_matrix_on_polynomials : Matrix (Fin 3) (Fin 3) (mv_poly_fin5 k) := Matrix.of fun m i => V k m (X (variable_index_map_matrix_derivation_solution i))

end Ring

def apply_derivation_to_power_series (δ : Derivation ℚ (mv_poly_fin5 ℚ) (mv_poly_fin5 ℚ)) (u : PowerSeries (mv_poly_fin5 ℚ)) : PowerSeries (mv_poly_fin5 ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def taylor_series_of_element (b : mv_poly_fin5 ℚ) : PowerSeries (mv_poly_fin5 ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def iterated_matrix_recurrence : ℕ → Matrix (Fin 3) (Fin 3) (mv_poly_fin5 ℚ)
  | 0 => 1
  | j + 1 => (iterated_matrix_recurrence j).map (D ℚ) + iterated_matrix_recurrence j * sl3_matrix_instance ℚ

def pairing_with_nu_definition : Matrix (Fin 3) (Fin 3) (PowerSeries (mv_poly_fin5 ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • iterated_matrix_recurrence j m k

def commutator_relation_e_d : Prop := ∀ (k : Type) [CommRing k] (b : mv_poly_fin5 k), D k (e k b) - e k (D k b) = discriminant_coeff k * h k b

def commutator_relation_h_d : Prop := ∀ (k : Type) [CommRing k] (b : mv_poly_fin5 k),
  D k (h k b) - h k (D k b) = -2 * x1_2 k * e k b + 2 * discriminant_coeff k * d_dx2 k b

def commutator_relation_f_d : Prop := ∀ (k : Type) [CommRing k] (b : mv_poly_fin5 k), D k (d_dx2 k b) - d_dx2 k (D k b) = -(x1_2 k * h k b)

def matrix_det_equals_24_times_scalar : Prop := ∀ (k : Type) [CommRing k], (derivation_matrix_on_polynomials k).det = 24 * poly_g k

def derivation_action_on_special_element : Prop := ∀ (k : Type) [CommRing k], D k (poly_f k) = -2 * x1_2 k * (2 * x0_2 k - 1) * poly_f k

def power_series_derivative_decomposition : Prop :=
  pairing_with_nu_definition.map (PowerSeries.derivative (R := mv_poly_fin5 ℚ)) =
    pairing_with_nu_definition.map (apply_derivation_to_power_series (D ℚ)) + pairing_with_nu_definition * (sl3_matrix_instance ℚ).map (PowerSeries.C (R := mv_poly_fin5 ℚ))

def power_series_derivative_scalar_multiple : Prop := pairing_with_nu_definition.map (PowerSeries.derivative (R := mv_poly_fin5 ℚ)) = (sl3_matrix_instance ℚ).map taylor_series_of_element * pairing_with_nu_definition

def derivation_commutes_with_matrix_action : Prop := ∀ (k : Fin 3) (b : mv_poly_fin5 ℚ),
  apply_derivation_to_power_series (V ℚ k) (taylor_series_of_element b) = ∑ m : Fin 3, pairing_with_nu_definition m k * taylor_series_of_element (V ℚ m b)

def power_series_coefficients_of_entry : Prop :=
  PowerSeries.coeff 0 (pairing_with_nu_definition 0 2) = 0 ∧ PowerSeries.coeff 1 (pairing_with_nu_definition 0 2) = 0 ∧
    PowerSeries.coeff 2 (pairing_with_nu_definition 0 2) = x1_2 ℚ ^ 2

def exp_half_product : Prop := commutator_relation_e_d ∧ commutator_relation_h_d ∧ commutator_relation_f_d ∧ matrix_det_equals_24_times_scalar ∧ derivation_action_on_special_element ∧ power_series_derivative_decomposition ∧ power_series_derivative_scalar_multiple ∧ derivation_commutes_with_matrix_action ∧ power_series_coefficients_of_entry

section torsion_valuation_setup

variable {sum_lo_sq_times K : Type*} [Field sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]

def matrix_from_element_and_half (l : K) : Matrix (Fin 3) (Fin 3) K := sl3_matrix_from_parameters (elliptic_torsion_conjecture.a l) (1 / 2)

def torsion_valuation_setup (s : K) (generator_difference : Derivation sum_lo_sq_times K K) (l : K) : Prop :=
  Transcendental sum_lo_sq_times s ∧ Module.Finite (IntermediateField.adjoin sum_lo_sq_times {s}) K ∧
    generator_difference l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def modified_derivative_sequence (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => generator_difference (n i) - generator_difference l * Matrix.mulVec (matrix_from_element_and_half l) n i

def three_row_matrix_from_sequence (generator_difference : Derivation sum_lo_sq_times K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, modified_derivative_sequence generator_difference l n, modified_derivative_sequence generator_difference l (modified_derivative_sequence generator_difference l n)] : Fin 3 → Fin 3 → K) j i

def derivation_evaluation_identity_matrix_derivation_solution (d : Derivation sum_lo_sq_times K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (variable_index_map_matrix_derivation_solution i)) =
    d (y 0) * aeval y (D ℤ (X (variable_index_map_matrix_derivation_solution i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (variable_index_map_matrix_derivation_solution i)))

end torsion_valuation_setup

def log_height_iteration_bound : Prop :=
  ∀ (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]
    (s : K) (generator_difference : Derivation sum_lo_sq_times K K) (l l' : K), torsion_valuation_setup s generator_difference l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map generator_difference = generator_difference l' • (matrix_from_element_and_half l' * Ψ) - generator_difference l • (Ψ * matrix_from_element_and_half l) → Ψ 0 2 = 0

def limit_height_properties : Prop :=
  ∀ (sum_lo_sq_times K : Type) [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]
    (s : K) (generator_difference : Derivation sum_lo_sq_times K K) (l : K), torsion_valuation_setup s generator_difference l →
    ∀ n : Fin 3 → K, n ≠ 0 → (three_row_matrix_from_sequence generator_difference l n).det ≠ 0

end

end elliptic_torsion_conjecture.M
