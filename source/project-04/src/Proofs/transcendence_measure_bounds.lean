import Proofs.multiplicity_height_bounds
import Proofs.weighted_capacity_covering_bounds
import Proofs.potential_envelope_approximation

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace bounded_height_framework.transcendence_height_bounds_2
open main_multivariable_approximation main_multivariable_approximation.cone_bound_implication_chain V.algebraic_independence_bounding

def linear_algebraic_independence_bound : Prop := ∀ (N n : ℕ) (C : cone_bound_implication_chain.kahler_pair N n) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (D : ℝ)
  (g : complex_vector_main_multivariable_approximation N ≃ₗ[ℂ] complex_vector_main_multivariable_approximation N) (c : Fin n → complex_vector_main_multivariable_approximation C.R), C.global_good_frame_hypothesis 0 φ → x ∈ C.nondegenerate_locus → C.toPair.submeanish_property 0 x →
  (∀ X, C.toPair.local_chart_compatibility X → X 0 = x → normalized_schur_complement (g x) (g (deriv X 0)) ≤ D) → C.polynomial_basis_property x c →
    gram_matrix_of_function (Fin.cons (g x) fun j => g (eval_polynomial_family C.field x (c j)) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) ≤
      squared_norm_sum_main_multivariable_approximation (g x) ^ (n + 1) * Real.exp (D + C.weighted_log_potential 0 φ x c)

def determinant_norm_bound_transcendence_height_bounds_3 : Prop := ∀ (N n : ℕ) (C : cone_bound_implication_chain.kahler_pair N n) (φ : complex_vector_main_multivariable_approximation N → ℝ) (x : complex_vector_main_multivariable_approximation N) (L : ℝ)
  (P : complex_vector_main_multivariable_approximation N →L[ℂ] complex_vector_main_multivariable_approximation n) (c : Fin n → complex_vector_main_multivariable_approximation C.R), C.global_good_frame_hypothesis 0 φ → x ∈ C.nondegenerate_locus → C.toPair.submeanish_property 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.local_chart_compatibility X → X 0 = x → squared_norm_sum_main_multivariable_approximation (P (deriv X 0)) ≤ L) → C.polynomial_basis_property x c →
    ‖(Matrix.of fun j => P (eval_polynomial_family C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.weighted_log_potential 0 φ x c)

def analytic_weighted_inequality : Prop := ∀ (N n : ℕ) (C : cone_bound_implication_chain.kahler_pair N n) (U : Set (complex_vector_main_multivariable_approximation n)) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N)
  (c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R) (g : complex_vector_main_multivariable_approximation n → ℂ) (w : complex_vector_main_multivariable_approximation n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ C.polynomial_basis_property (χ t) (c t) ∧
    (∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (pigeonhole_large_coordinate j)) ∧ g t ≠ 0 ∧
    w t = C.weighted_log_potential 0 (C.infimum_of_admissible_values 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.global_good_frame_hypothesis 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, def_local_max_sublevel_set (Real.exp (C.weighted_log_potential 0 (C.infimum_of_admissible_values 0) (χ t) (c t))) w t

def vanishing_derivative_condition {N n : ℕ} (C : Pair N n) (η : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation n) (L : ℝ) (x : complex_vector_main_multivariable_approximation N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.local_chart_compatibility X → X 0 = x → squared_norm_sum_main_multivariable_approximation (fderiv ℂ η x (deriv X 0)) ≤ L

def main_transcendence_measure_bound_transcendence_height_bounds_3 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : implicit_function_data_main_multivariable_approximation n) (u : cone_bound_implication_chain.cone_comparison_data C Z),
  0 < n → (∀ p ∈ Z.cone_set, ∃ D, ∀ᶠ x in 𝓝 (Z.ratio_def u.num 1 p), C.derivative_bound x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.cone_set, eval p.1 h ≠ 0 → C.submeanish_property 0 (Z.ratio_def u.num 1 p)) →
  ∃ (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (A : ℝ), Z.admissible_weight_bounded_integrable w ∧ (∀ p ∈ Z.cone_set, w p ≤ A + 1 * Real.log (1 + squared_norm_sum_main_multivariable_approximation p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (squared_norm_sum_main_multivariable_approximation (Z.ratio_def u.num 1 p))) ∧
    ∀ (η : complex_vector_main_multivariable_approximation (M + 1) → complex_vector_main_multivariable_approximation n) (L : ℝ) U t, 0 < L → Z.local_section U t →
      (∀ ξ ∈ U, vanishing_derivative_condition C η L (Z.ratio_def u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        def_local_max_sublevel_set ((3 * L ^ n)⁻¹ * def_jacobian_determinant_norm_sq (fun ζ => η (Z.ratio_def u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def homogeneous_polynomial_vanishing_condition : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (complex_vector_main_multivariable_approximation (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → height_bound_algebraic_independence S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.nondegenerate_locus, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.cone_set, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.nondegenerate_locus, eval x (a₀ 0) ≠ 0 → squared_norm_sum_main_multivariable_approximation (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    vanishing_derivative_condition C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def structure_embedding : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : complex_vector_main_multivariable_approximation n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def bounded_roots_of_polynomial_system (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ main_estimates_and_descent g (H b)) → ∃ h_complexity_nn : complex_vector_main_multivariable_approximation n, ∀ η ∈ ball h_complexity_nn (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def implies_linear_algebraic_independence_bound : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → regularity_conditions → cone_bound_implication_chain.differential_operator_axiom_holds → cone_bound_implication_chain.disk_analytic_bound → linear_algebraic_independence_bound
def implies_determinant_norm_bound : Prop := weight_bound_properties → cone_regularization_property → regularity_conditions → linear_algebraic_independence_bound → determinant_norm_bound_transcendence_height_bounds_3
def implies_analytic_weighted_inequality : Prop := second_derivative_axioms → weight_bound_properties → cone_regularization_property → main_implication_framework → cone_bound_implication_chain.differential_operator_axiom_holds → cone_bound_implication_chain.admissible_potential_axioms → cone_bound_implication_chain.potential_local_approximation →
  analytic_weighted_inequality
def implies_main_transcendence_measure_bound : Prop := cauchy_integral_torus → weight_bound_properties → hessian_eigenvalue_bounds → regularity_conditions → cone_bound_implication_chain.gauss_norm → cone_bound_implication_chain.admissible_potential_axioms →
  cone_bound_implication_chain.disk_analytic_bound → cone_bound_implication_chain.local_log_bound_on_cone → determinant_norm_bound_transcendence_height_bounds_3 → analytic_weighted_inequality → main_transcendence_measure_bound_transcendence_height_bounds_3
def implies_homogeneous_polynomial_vanishing : Prop := weight_bound_properties → homogeneous_polynomial_vanishing_condition
def lift_implies_bounded_roots : Prop := ∀ G G', Lift G G' → bounded_roots_of_polynomial_system G'

end bounded_height_framework.transcendence_height_bounds_2
