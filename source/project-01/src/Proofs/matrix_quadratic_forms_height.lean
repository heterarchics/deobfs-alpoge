import Proofs.diophantine_approximation_conjecture
import Proofs.affine_cover_height_bounds
import Proofs.modular_polarization_data

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_spec AlgebraicGeometry Matrix Height Module NumberField

structure abelian_variety_structure_matrix_quadratic_forms {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (g k N m : ℕ) where
  fin2_decompose : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, fin2_decompose)
  exp : (Fin g → ℂ) →+ valuation_ring_structure A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  lift_coefficient_tuple : affine_cover_data_matrix_quadratic_forms A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  schematization_data_2 : schematization_data parameter exp
  symm_implies : symmetric_positive_definite_imaginary Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ lattice_from_period_matrix_abelian_variety_classification Ω
  exponent : ∀ v ∈ lattice_from_period_matrix_abelian_variety_classification Ω, k • exp (linear *ᵥ v) = 0
  complex_analytic_subalgebra_discriminant_fiber_algebra : ∀ l, structure_differentiable_at_zero Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ affine_transform Ω x) = 0 → sqrt_eight_lambda_eta (N ^ 2 : ℕ) x (form l) = form l
  finite_rank_spanning_set : ∀ b, (fun x => evaluation_2 N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  variable_inclusion_map_substitution_polynomial_construction : ∀ x, lift_coefficient_tuple.lifts_to (exp (linear *ᵥ affine_transform Ω x)).additive_spec_hom_left_component (form · x)

def quadratic_log_height_bound {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def bounded_degree_extension_existence_matrix_quadratic_forms (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) σ m
  (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m) (P : valuation_ring_structure A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → ample_line_bundle P → (∀ j, X.lift_coefficient_tuple.lifts_to (j • P).additive_spec_hom_left_component (z j)) → quadratic_log_height_bound z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    residue_pair_def i y (evaluate_quadratic_form N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def valid_parameters_condition (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * def_factorial_power_bound g ≤ N ∧ 16 ∣ N

def main_conjunction_of_results_matrix_quadratic_forms_2 : Prop :=
  (elimination_height_bounds.height_bound_system → ∀ g k N n, valid_parameters_condition g N → ∃ c, bounded_degree_extension_existence_matrix_quadratic_forms g k N n c (·.natAbs ≤ n)) ∧
  (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → valid_parameters_condition g N →
    bounded_degree_extension_existence_matrix_quadratic_forms g k N n (c n) (·.natAbs ≤ n)) ∧
  (elimination_height_bounds.pls_height_bound_system → ∀ g k N d, valid_parameters_condition g N → ∃ c, bounded_degree_extension_existence_matrix_quadratic_forms g k N d c fun _ => True)

def existence_of_structured_data_matrix_quadratic_forms : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) g (F : abelian_variety_multiplicative_structure A e g) χ E
  k N, cyclotomic_character_action χ → polarization_condition_matrix_quadratic_forms_2 F.complex E k → k ≠ 0 → (∀ s, modular_polarization_relation (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (abelian_variety_structure_matrix_quadratic_forms A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) g k N m)

def existence_of_bounded_height_sequence_matrix_quadratic_forms : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) σ g k N m (X : abelian_variety_structure_matrix_quadratic_forms A σ g k N m)
  (P : valuation_ring_structure A (RingHom.id K)), N ≠ 0 → 16 ∣ N → ample_line_bundle P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.lift_coefficient_tuple.lifts_to (j • P).additive_spec_hom_left_component (z j)) ∧ ∃ η, quadratic_log_height_bound z η

def existence_base_case : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : field_structure_def) (_ : NumberField K) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : _) (m : ℕ)
  (_ : abelian_variety_structure_matrix_quadratic_forms A σ 1 1 N m) (P : valuation_ring_structure A (RingHom.id K)), ample_line_bundle P

end matrix_quadratic_forms_2
