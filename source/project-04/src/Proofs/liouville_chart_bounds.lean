import Proofs.weight_function_modular_axioms

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

def liouville_zero_set_property : Prop := ∀ (n : ℕ) (O : Set (complex_vector_main_multivariable_approximation n)) (h : complex_vector_main_multivariable_approximation n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : complex_vector_main_multivariable_approximation n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def exp_dominance_condition : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def chart_function_algebra_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n), U.valid_branch_chart →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.polynomial_growth_holomorphic fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.polynomial_growth_holomorphic f → U.polynomial_growth_holomorphic g → U.polynomial_growth_holomorphic (f + g) ∧ U.polynomial_growth_holomorphic (f * g)) ∧
  (∀ f g, U.polynomial_growth_holomorphic f → EqOn f g U.Ω → U.polynomial_growth_holomorphic g) ∧
  ∀ f, U.polynomial_growth_holomorphic f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.fiber_of_p ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def chart_weighted_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.valid_branch_chart → (∀ i, U.polynomial_growth_holomorphic (W i)) → (∀ x ∈ U.Ω, 0 < le_sq_bound W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * le_sq_bound W x

def analytic_growth_bound_covering_map_analytic_foundations : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = le_sq_bound f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def chart_bounded_variation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (B : X → ℝ), U.valid_branch_chart →
  U.vertical_independent B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.local_section (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def hypothesis_bundle_discriminant_height_main : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (h : X → ℂ), U.connected_branch_chart →
  U.polynomial_growth_holomorphic h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.polynomial_growth_holomorphic (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.polynomial_growth_holomorphic (f i)) → U.Indep f h → U.polynomial_growth_holomorphic g → U.polynomial_growth_holomorphic g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def local_derivative_factorization : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (f : X → ℂ), U.valid_branch_chart →
  U.polynomial_growth_holomorphic f → ∃ D : Fin n → X → ℂ, (∀ j, U.polynomial_growth_holomorphic (D j)) ∧ ∀ O σ, U.local_section O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def step_indicator_diff_orthogonal_pair_lattice_steps {X : Type} {n : ℕ} (U V : structure_with_polynomial_data X n) : structure_with_polynomial_data X n := ⟨V.Ω, U.p, U.Δ⟩

def refinement_preserves_pullback : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : structure_with_polynomial_data X n) (J : X → ℂ), U.connected_branch_chart →
  U.graded_automorphism V J → V.connected_branch_chart ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.degree_d_covering π d → V.degree_d_covering π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((step_indicator_diff_orthogonal_pair_lattice_steps U V).pull π).holomorphic_on_chart f ↔ (V.pull π).holomorphic_on_chart f) ∧
      ∀ f, (U.pull π).polynomial_growth_holomorphic f → (V.pull π).polynomial_growth_holomorphic f

def integral_change_of_variables_covering_map_analytic_foundations : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : structure_with_polynomial_data X n) (J : X → ℂ), U.connected_branch_chart →
  U.graded_automorphism V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.top_val g = U.top_val fun x => ‖J x‖ₑ ^ 2 * g x

def factor_through_subvariety : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (punctured_disk (e i) r) ∧
      ∀ s ∈ punctured_disk (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ punctured_disk (e z.1) r ∧ σ z.1 z.2 = x

def finite_integral_local_chart : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.top_val (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in punctured_disk (e i) (r / 2), g (σ i s) * ‖deriv (branch_map (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def covering_polynomial_vanishing : Prop := ∀ (X : Type) [TopologicalSpace X] (C : structure_with_polynomial_data X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, log_growth_condition_height_bound_conjectures_3 (σ i) φ (a i)) → C.log_asymptotic_bound φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.max_fiber_cardinality

def main_theorem_combined_covering_map_analytic_foundations : Prop := verification_structure_A → covering_analytic_extension → liouville_zero_set_property

def hypothesis_a_implies_b_covering_map_analytic_foundations : Prop := verification_structure_A → covering_analytic_extension

def hypothesis_c_implies_d : Prop := liouville_zero_set_property → covering_basic_properties

def covering_basic_implies_polynomial_norm_bound : Prop := covering_basic_properties → covering_measure_properties

def covering_basic_implies_covering_pullback : Prop := covering_basic_properties → dual_map_properties

def liouville_implication_chain : Prop := verification_structure_A → liouville_zero_set_property → covering_analytic_extension → Liouville

def liouville_implies : Prop := covering_basic_properties → Liouville → chart_function_algebra_property

def implies_covering_map_analytic_foundations_2 : Prop := covering_basic_properties → Liouville → chart_function_algebra_property → chart_weighted_bound

def implies_covering_map_analytic_foundations_3 : Prop := covering_basic_properties → chart_function_algebra_property → chart_weighted_bound → covering_algebraic_closure_properties

def liouville_and_covering_implies_slice_properties : Prop := liouville_zero_set_property → covering_basic_properties → covering_slice_properties

def slice_properties_implies_linear_substitution_properties : Prop := covering_slice_properties → covering_linear_substitution_properties

def covering_and_growth_bound_implies_local_bound : Prop := covering_basic_properties → analytic_growth_bound_covering_map_analytic_foundations → covering_local_bound_estimate

def four_hypotheses_implies_chart_weighted_bound : Prop := verification_structure_A → covering_basic_properties → exp_dominance_condition → chart_weighted_bound → chart_bounded_variation

def prop_implication_chain_m : Prop := verification_structure_A → covering_basic_properties → exp_dominance_condition → chart_bounded_variation → weighted_bound_with_powers

def three_hypotheses_implies_vanishing_order_bound : Prop := verification_structure_A → covering_basic_properties → vanishing_order_bound_height_bound_conjectures_3

def chart_growth_implies_finiteness : Prop := covering_basic_properties → covering_measure_properties → covering_algebraic_closure_properties → covering_local_bound_estimate → weighted_bound_with_powers → vanishing_order_bound_height_bound_conjectures_3 → chart_growth_and_finiteness

def covering_implies_function_algebra : Prop := covering_basic_properties → chart_function_algebra_property → hypothesis_bundle_discriminant_height_main

def modular_axioms_implies_derivative_factorization : Prop := verification_structure_A → covering_basic_properties → exp_dominance_condition → local_derivative_factorization

def modular_axioms_implies_refinement_preserves_pullback : Prop := verification_structure_A → liouville_zero_set_property → covering_basic_properties → dual_map_properties → covering_algebraic_closure_properties → refinement_preserves_pullback

def covering_implies_integral_change_of_variables : Prop := covering_basic_properties → covering_measure_properties → refinement_preserves_pullback → integral_change_of_variables_covering_map_analytic_foundations

def jacobian_automorphism_implies_chart_compatibility : Prop := covering_basic_properties → covering_measure_properties → dual_map_properties → covering_analytic_extension → refinement_preserves_pullback → integral_change_of_variables_covering_map_analytic_foundations → chart_compatibility_under_jacobian

def modular_axioms_implies_local_chart_refinement : Prop := verification_structure_A → covering_basic_properties → covering_algebraic_closure_properties → hypothesis_bundle_discriminant_height_main → local_derivative_factorization → local_chart_refinement

def covering_implies_quadratic_recurrence_condition : Prop := covering_basic_properties → covering_algebraic_closure_properties → hypothesis_bundle_discriminant_height_main → local_chart_refinement → coordinate_jacobian_bound

def local_branched_cover_implies_chart_parametrizable : Prop := factor_through_subvariety → one_dim_chart_parametrizable

def covering_props_and_polynomial_bound_implies_finite_integral_chart : Prop := covering_basic_properties → covering_measure_properties → finite_integral_local_chart

def covering_props_implies_polynomial_vanishing : Prop := covering_basic_properties → covering_polynomial_vanishing

def implication_prop_b_covering_map_analytic_foundations : Prop := covering_basic_properties → finite_integral_local_chart → covering_polynomial_vanishing → one_dim_chart_analytic_properties

def chain_of_five_props_implies_height_function_structure : Prop := covering_basic_properties → dual_map_properties → covering_algebraic_closure_properties → one_dim_chart_parametrizable → one_dim_chart_analytic_properties → degree_functional_properties

structure conjunction_bundle_main_implication_framework : Prop where
  distance_p1X_2L : exp_dominance_condition
  analytic_growth_bound : analytic_growth_bound_covering_map_analytic_foundations
  factor_subvariety : factor_through_subvariety
  main_result_102 : main_theorem_combined_covering_map_analytic_foundations
  covering_analytic_ext : hypothesis_a_implies_b_covering_map_analytic_foundations
  covering_basic_props : hypothesis_c_implies_d
  covering_implies_bound : covering_basic_implies_polynomial_norm_bound
  dual_algebra_extension_and_product_statement : covering_basic_implies_covering_pullback
  liouville : liouville_implication_chain
  liouville_implies_2 : liouville_implies
  implies_covering_map_analytic_foundations_2_2 : implies_covering_map_analytic_foundations_2
  covering_map : implies_covering_map_analytic_foundations_3
  covering_slice : liouville_and_covering_implies_slice_properties
  h_covering_linear_sub : slice_properties_implies_linear_substitution_properties
  bernstein : covering_and_growth_bound_implies_local_bound
  oscillation : four_hypotheses_implies_chart_weighted_bound
  pointwise : prop_implication_chain_m
  three_implies_bound : three_hypotheses_implies_vanishing_order_bound
  chart_growth_finiteness : chart_growth_implies_finiteness
  instance_construction_discriminant_height_main : covering_implies_function_algebra
  derivations_from_coordinate_map : modular_axioms_implies_derivative_factorization
  modular_implies_refinement : modular_axioms_implies_refinement_preserves_pullback
  covering_integral_change : covering_implies_integral_change_of_variables
  jacobian_groupoid_props : jacobian_automorphism_implies_chart_compatibility
  local_chart_refinement_2 : modular_axioms_implies_local_chart_refinement
  exact_transcendence_degree_integrality : covering_implies_quadratic_recurrence_condition
  cover_implies_param : local_branched_cover_implies_chart_parametrizable
  implies_finite_chart : covering_props_and_polynomial_bound_implies_finite_integral_chart
  covering_implies_vanishing : covering_props_implies_polynomial_vanishing
  one_dim_chart_analytic : implication_prop_b_covering_map_analytic_foundations
  chain_implies_height_structure : chain_of_five_props_implies_height_function_structure

theorem conjunction_bundle_main_implication_framework.f_is_additive (s : conjunction_bundle_main_implication_framework) (k : verification_structure_A) : entropy_admissibility := by
  have rem := s.covering_analytic_ext k
  have root_in_subfield := s.main_result_102 k rem
  have sh := s.covering_basic_props root_in_subfield
  have upper_half_digit := s.covering_implies_bound sh
  have co := s.dual_algebra_extension_and_product_statement sh
  have li := s.liouville k root_in_subfield rem
  have mem_iterated_kernel_iff := s.liouville_implies_2 sh li
  have fl := s.implies_covering_map_analytic_foundations_2_2 sh li mem_iterated_kernel_iff
  have deg_lex_monomial_order := s.covering_map sh mem_iterated_kernel_iff fl
  have sl := s.covering_slice root_in_subfield sh
  have be := s.bernstein sh s.analytic_growth_bound
  have power_2 := s.pointwise k sh s.distance_p1X_2L (s.oscillation k sh s.distance_p1X_2L fl)
  have j_sigma_mul_epsilon_sigma := s.three_implies_bound k sh
  have al := s.instance_construction_discriminant_height_main sh mem_iterated_kernel_iff
  have ch := s.modular_implies_refinement k root_in_subfield sh co deg_lex_monomial_order
  have re := s.local_chart_refinement_2 k sh deg_lex_monomial_order al (s.derivations_from_coordinate_map k sh s.distance_p1X_2L)
  have en := s.cover_implies_param s.factor_subvariety
  have el := s.one_dim_chart_analytic sh (s.implies_finite_chart sh upper_half_digit) (s.covering_implies_vanishing sh)
  exact ⟨k, sh, upper_half_digit, co, sl, s.h_covering_linear_sub sl, rem, deg_lex_monomial_order, be, power_2, s.chart_growth_finiteness sh upper_half_digit deg_lex_monomial_order be power_2 j_sigma_mul_epsilon_sigma,
    s.jacobian_groupoid_props sh upper_half_digit co rem ch (s.covering_integral_change sh upper_half_digit ch), re, s.exact_transcendence_degree_integrality sh deg_lex_monomial_order al re, en, el,
    s.chain_implies_height_structure sh co deg_lex_monomial_order en el, j_sigma_mul_epsilon_sigma⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
