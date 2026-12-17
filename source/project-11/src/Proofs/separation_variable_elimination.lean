import Proofs.diophantine_elimination
import Proofs.dual_number_product_coeff
import Proofs.good_function_properties

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial _root_.NumberField _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
  bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open Fintype (card)

def separation_property_variable_elimination_step_group {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |edge_point e v (ξ i)| ≤ |aeval e (ξ i)| ∧ padic_derivative_bound M e v (ξ i)) → v = 0

def relative_closeness {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def extend_polynomials_with_option (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def main_separation_hypothesis : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, separation_property_variable_elimination_step_group ξ c M (e j)) →
  (∀ j, relative_closeness ξ η (e (some j)) (e none)) → ∃ coloring_exists : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ collision_with_bounded_evaluation (extend_polynomials_with_option k ξ) (fun l => e l.1 l.2) M ρ coloring_exists

def polynomial_eval_bounds : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, main_estimates_and_descent c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        relative_closeness ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def diophantine_approximation_hypothesis : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, main_estimates_and_descent (2 ^ a) (ξ i)) →
  c ≤ sub_fin_succ 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ complexity_parameter_variable_elimination_step_group (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, separation_property_variable_elimination_step_group ξ c M fun l => e j l) →
  (∀ j, relative_closeness ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    diophantine_approximation_property_def m (complexity_parameter_variable_elimination_step_group (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def finite_set_cardinality_hypothesis : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, main_estimates_and_descent (2 ^ a) (ξ i)) → c ≤ sub_fin_succ 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (sub_fin_succ 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ separation_property_variable_elimination_step_group ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def tower_bound_variable_elimination_step_group (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def bounded_evaluation_condition_variable_elimination_step_group {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), chain_and_tails_property w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (edge_point (fst_divisor_height z) (dual_product_coeff z β) (ξ i)) ≤
      Λ * w (aeval (fst_divisor_height z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * edge_point z β x) ≤ Λ

def variable_covering_condition {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → bounded_evaluation_condition_variable_elimination_step_group B ξ (∑ a, C (lam a) * X a)

def polynomial_family_existence : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  main_estimates_and_descent ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, main_estimates_and_descent (sub_fin_succ 2 ((g + 2) ^ 4)) (ξ i)) ∧
        bounded_evaluation_condition_variable_elimination_step_group (sub_fin_succ 2 ((g + 2) ^ 2)) ξ x

def extended_family_existence : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, main_estimates_and_descent (sub_fin_succ 2 ((g + 3) ^ 4)) (ξ i)) ∧ variable_covering_condition (sub_fin_succ 2 ((g + 3) ^ 2)) g ξ

def integrality_conclusion : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      variable_covering_condition B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → valuation_radical_condition.radical_condition m (τ (z a)) →
      (fst_divisor_height z = fun i => (e i : F)) →
  ((dual_product_coeff z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, padic_derivative_bound (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def minpoly_coeff_bound_condition : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      variable_covering_condition B (n + 1) ξ → valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z →
  (minpoly ℚ (z 0)).natDegree = d → separation_property_variable_elimination_step_group ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def cardinality_bound_condition : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (sub_fin_succ 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def axiom_scheme_six_param_bound : Prop := malle_conjecture_number_field_counting.bounded_discriminant_counting fun g => sub_fin_succ 6 (7 * (g + 4) ^ 4)

def axiom_scheme_six_exp27_bound : Prop := minimal_poly_height_bounds.good_function_properties fun g => sub_fin_succ 6 ((g + 2) ^ 27)

def cluster_implication_prop : Prop := polynomial_l1_norm_height → dichotomy_with_collision → main_separation_hypothesis → diophantine_approximation_hypothesis
def count_implication_prop : Prop := existence_of_bad_tuple → polynomial_eval_bounds → diophantine_approximation_hypothesis → finite_set_cardinality_hypothesis
def iterate_growth_bounds_2 : Prop := polynomial_l1_norm_height → multivariate_product_lift → coefficient_extraction_lift fun g => tower_bound_variable_elimination_step_group (2 * g + 1)
def speed_implication_prop : Prop := polynomial_l1_norm_height → aeval_perturbation_formulas → monomial_product_dual_number → telescoping_theta_bound → integer_combination_bound →
  (coefficient_extraction_lift fun g => tower_bound_variable_elimination_step_group (2 * g + 1)) → polynomial_family_existence
def linear_implication_chain : Prop := polynomial_l1_norm_height → polynomial_family_existence → extended_family_existence
def integral_implication_chain : Prop := seminorm_approximation_pairings.weighted_family.finite_place_evaluation → valuation_radical_condition.bounded_aeval_valuation_prop →
    nonarchimedean_abs_bounds → nonarchimedean_beta_bound →
    integrality_conclusion
def polynomial_evaluation_identities : Prop := nonarchimedean_abs_bounds → lagrange_interpolation_degree → algebraic_integer_number_field_embedding → integrality_conclusion →
    minpoly_coeff_bound_condition
def minimal_cardinality_implication_chain : Prop :=
  minpoly_coefficient_bounds → extended_family_existence → minpoly_coeff_bound_condition → finite_set_cardinality_hypothesis → cardinality_bound_condition
def power_tower_growth_bounds : Prop := valuation_radical_condition.divisibility_implies_valuation_condition → number_field_generator_bound_padic_derivative_nondegeneracy →
    cardinality_bound_condition →
    axiom_scheme_six_param_bound
def all_axioms_implication : Prop := axiom_scheme_six_param_bound → axiom_scheme_six_exp27_bound

structure main_hypotheses_bundle_variable_elimination_step_group : Prop where
  f_is_additive : polynomial_l1_norm_height
  prime_count_in_range : seminorm_approximation_pairings.finite_places_bijection.finite_places_bijection_primes
  card_fin_option_le_nq : seminorm_approximation_pairings.weighted_family.finite_place_evaluation
  radical : valuation_radical_condition.bounded_aeval_valuation_prop
  discriminant : valuation_radical_condition.divisibility_implies_valuation_condition
  generated : number_field_generator_bound_padic_derivative_nondegeneracy
  trivial_index_instantiation : minpoly_coefficient_bounds
  short : collision_existence
  roots : vandermonde_main_results.hypotheses_bundle_dual_number_product_coefficients
  mono : witt_vector_height_assembly.hensel_lift_transcendence.submatrix_preservation_hensel_lift_transcendence_2

structure hypotheses_bundle_dual_number_product_coefficients : Prop where
  cut : iterated_derivative_bounds_2
  constraint_poly_hensel_lift_transcendence : extension_with_linear_independence
  power_param : padic_norm_log_properties
  height : rational_height_bounds_2
  step : implies_main_dichotomy
  frames : iterated_sequence_growth
  chain_indicator : chain_indicator_evaluation
  avoid : existence_of_bad_tuple
  main_result_29 : main_separation_hypothesis
  cells : polynomial_eval_bounds
  cluster : cluster_implication_prop
  count : count_implication_prop
  cone_zero_set_characterization : iterate_growth_bounds_2
  speed : speed_implication_prop
  linear : linear_implication_chain
  integral : integral_implication_chain
  span_equality_bound_via_cubic_exp : polynomial_evaluation_identities
  minimal : minimal_cardinality_implication_chain
  core : power_tower_growth_bounds
  all : all_axioms_implication

theorem main_theorem_conclusion_variable_elimination_step_group (k : main_hypotheses_bundle_variable_elimination_step_group) (s : hypotheses_bundle_dual_number_product_coefficients) (normalized_weyl_element : witt_vector_height_assembly.hensel_lift_transcendence.main_theorem_statement_hensel_lift_main_2) :
    axiom_scheme_six_exp27_bound :=
  have chain_indicator := s.chain_indicator k.f_is_additive k.short
      (s.frames s.cut (s.step s.constraint_poly_hensel_lift_transcendence (s.power_param k.prime_count_in_range) k.mono s.height normalized_weyl_element))
  have linear := s.linear k.f_is_additive (s.speed k.f_is_additive k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.cone_zero_set_characterization k.f_is_additive (k.roots.roots k.f_is_additive)))
  s.all (s.core k.discriminant k.generated (s.minimal k.trivial_index_instantiation linear
    (s.span_equality_bound_via_cubic_exp k.roots.chain_from_atTop_convergence k.roots.dual_product_coeff k.roots.split
    (s.integral k.card_fin_option_le_nq k.radical k.roots.chain_from_atTop_convergence k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.f_is_additive chain_indicator s.main_result_29))))

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
