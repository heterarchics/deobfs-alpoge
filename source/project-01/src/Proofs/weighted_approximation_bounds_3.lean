import Proofs.irreducibility_framework
import Proofs.bounded_height_framework_2

noncomputable section

open MvPolynomial Metric Filter Topology bounded_height_framework_2 bounded_height_framework_2.V.extended_scheme_height_properties bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems

def second_order_local_max_bound : Prop := ∀ (p : ℕ) (w ψ : complex_vector_main_multivariable_approximation p → ℝ) (y v : complex_vector_main_multivariable_approximation p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  derivation_frame_existence.local_lower_bound_via_analytic (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ quadratic_defect ψ y v

def valuation_log_sup {n : ℕ} (l : ℝ) (y : complex_vector_main_multivariable_approximation n) (q : complex_vector_main_multivariable_approximation n × ℂ) : ℝ := l * Real.log (1 + squared_norm_vector (q.1 - y))

open Classical in
def local_approximation_bound : Prop := ∀ (n : ℕ) (Z : abelian_variety_data n), ∃ a : ℕ, ∀ (U : Set (complex_vector_main_multivariable_approximation n)) (t : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) (r : ℝ),
  Z.valid_local_branch U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (l : ℝ) (g : complex_vector_main_multivariable_approximation n → ℂ),
    Z.admissible_weight_bounded_integrable w → 1 ≤ l → compact_support_test_function (ball y r) g → ∃ h, Z.compatible_with_branches h ∧ ∀ U' t', Z.valid_local_branch U' t' →
      top_val U' (fun ξ => Z.distance_p1X_2L a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + valuation_log_sup l y (ξ, t' ξ)) ≤
        C * top_val (ball y r) (fun ξ => squared_norm_vector fun j => complex_holomorphic_derivative g ξ (pigeonhole_large_coordinate j)) fun ξ => w (ξ, t ξ) + valuation_log_sup l y (ξ, t ξ)

def good_sequence_properties {n : ℕ} (Z : abelian_variety_data n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) : Prop := (∀ q ∈ Z.matrix_factorization_consequence, 0 ≤ W q) ∧ (∃ q ∈ Z.matrix_factorization_consequence, 0 < W q) ∧
  (∀ U t, Z.valid_local_branch U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.admissible_weight_bounded_integrable fun q => Real.log (max (W q) ε)

def compactness_subsequence_limit : Prop := ∀ (n : ℕ) (Z : abelian_variety_data n) (h : ℕ → complex_vector_main_multivariable_approximation n × ℂ → ℂ), (∀ i, Z.compatible_with_branches (h i)) →
  (∀ U t, Z.valid_local_branch U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, top_val (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.compatible_with_branches f ∧
      ∀ q ∈ Z.matrix_factorization_consequence, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def weighted_log_integral_bound : Prop := ∀ (n m : ℕ) (Z : abelian_variety_data n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ), good_sequence_properties Z W → ∃ (a l : ℕ) (h : complex_vector_main_multivariable_approximation n × ℂ → ℂ)
  (B : NNReal), Z.compatible_with_branches h ∧ (∃ q ∈ Z.matrix_factorization_consequence, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.valid_local_branch U t →
    top_val U (fun ξ => Z.distance_p1X_2L a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + squared_norm_vector ξ)) ≤ B

def vanishing_weight_divisibility : Prop := ∀ (n c : ℕ) (Z : abelian_variety_data n) (W : complex_vector_main_multivariable_approximation n × ℂ → ℝ) (π : complex_vector_main_multivariable_approximation n × ℂ → ℂ) (B : ℝ), good_sequence_properties Z W →
  (∀ U t, Z.valid_local_branch U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.matrix_factorization_consequence, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.field_sum_sq_bound‖ ^ c ≤ B * (1 + squared_norm_vector q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.matrix_factorization_consequence, ring_hom_from_pq S q ≠ 0) ∧ (∀ q ∈ Z.matrix_factorization_consequence, W q = 0 → ring_hom_from_pq S q = 0) ∧
      (Z.compatible_with_branches π → (∀ q ∈ Z.matrix_factorization_consequence, 0 < W q) → ∃ S', ∀ q ∈ Z.matrix_factorization_consequence, ring_hom_from_pq S' q = ring_hom_from_pq S q * π q)

def evaluation_surjectivity_property : Prop := reduction_scheme fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : abelian_variety_data p)
  (ev : complex_vector_main_multivariable_approximation p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.matrix_factorization_consequence, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.field_sum_sq_bound‖ ≤ B * (1 + squared_norm_vector q.1) ^ c) ∧
    (∀ U t, Z.valid_local_branch U t → valid_local_branch τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.matrix_factorization_consequence, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.matrix_factorization_consequence, ev q f = ev q g * ring_hom_from_pq S q) ∧ (f = 0 → ∀ q ∈ Z.matrix_factorization_consequence, ring_hom_from_pq S q = 0)

structure full_assumptions_bundle_extended : Prop extends derivation_frame_existence.main_assumptions_bundle where
  equiv_solution_concepts : equiv_two_solution_concepts
  harmonic_approx : harmonic_polynomial_approx
  weighted_approximation_2 : weighted_approximation
  analytic_continuation_imaginary_axis : implicit_function_existence_main_multivariable_approximation
  pointwise : weighted_bound_with_powers
  liouville_growth : polynomial_divisibility_property_main_multivariable_approximation
  wedge_well_defined : derivation_frame_existence.auxiliary_derivations_analytic_property

structure resolution_implication_chain : Prop where
  resolve : full_assumptions_bundle_extended → coordinate_ratio_extension
  derivation_valuation_main_2 : full_assumptions_bundle_extended → derivation_frame_existence.derivation_axioms → derivation_valuation_main
  second_order_bound : full_assumptions_bundle_extended → second_order_local_max_bound
  measure_comparison : full_assumptions_bundle_extended → multivariate_ideal_membership → second_order_local_max_bound → measure_comparison_inequality
  resolution_implies_bound : full_assumptions_bundle_extended → local_approximation_bound
  compactness_limit : full_assumptions_bundle_extended → compactness_subsequence_limit
  vanishing_hom_set : full_assumptions_bundle_extended → local_approximation_bound → compactness_subsequence_limit → weighted_log_integral_bound
  vanishing_divisibility : full_assumptions_bundle_extended → weighted_log_integral_bound → vanishing_weight_divisibility
  resolution_implication : full_assumptions_bundle_extended → evaluation_surjectivity_property
  proliferation_weight : field_generation_and_discriminant_condition → nonvanishing_density_property → second_order_local_max_bound → vanishing_weight_divisibility → evaluation_surjectivity_property → abstract_proliferation_with_weight

theorem main_resolution_theorem_ideal_saturation_main_theorems (o : auxiliary_data_spectral_sl2_analytic) (u : irreducibility_data) (q : closure_axioms_structure) (ratio_le_sum_cross : transcendence_prop_statement) (z : full_assumptions_bundle_extended) (y : resolution_implication_chain) : prop_valuation_transfer_condition ∧ prop_ideal_valuation_transfer_condition :=
  deduce_main_conclusions o u q ratio_le_sum_cross (y.resolve z) (y.measure_comparison z (q.null o) (y.second_order_bound z)) (y.proliferation_weight (q.field_gen_discriminant o) (q.nonvanishing_density o)
    (y.second_order_bound z) (y.vanishing_divisibility z (y.vanishing_hom_set z (y.resolution_implies_bound z) (y.compactness_limit z))) (y.resolution_implication z))
    (y.derivation_valuation_main_2 z o.derivation_axioms_2)

end ideal_saturation_main_theorems
