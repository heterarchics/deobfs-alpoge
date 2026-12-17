import Proofs.theta_abelian_heights_2
import Proofs.over_bound_good_constant
import Proofs.eight_fold_decomposition_transfer
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open galois_stabilizer_arithmetic ring_automorphism_lifting.K vanishing_ideal_cone_geometry Module NumberField matrix_quadratic_forms_2 matrix_quadratic_forms_2.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations (proper_integral_group_scheme transcendence_basis_data_gaussian_theta_transformations)
open bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main (abelian_variety_data is_g_invariant_measurable equivariant_ratio_condition equivalent_under_automorphism lift_to_extended_index multiplication_closure_property derivation_restrictions_and_valuation)
def conditional_on_K_parameters (G : ℕ) : ℕ := 4 * (tower_exponent_bound_matrix_quadratic_forms G 4).factorial
def main_height_bound_with_discriminant_correction : Prop := ∀ [Algebra Q ℂ] (K L : intermediate_field_Q_abelian_variety_classification) [NumberField K] [NumberField L] (A : proper_integral_group_scheme K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), abelian_variety_data A L W ι G δ n → A.dim ≠ 0 → ∀ (m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim) (H : ℝ), m.analytic_extension_into_cone →
    bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.height_bound_property_smooth_frame_approximation_height_bounds m H → derivation_restrictions_and_valuation K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def galois_fixed_point_via_factorial_coprime_primes : Prop := tree_node_tree_pullback_submodule fun {K _ A _} c => ∃ (s : extended_period_data c) (z : theta_data_structure (8 * A.dim) (conditional_on_K_parameters (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : stabilizer_of_intermediate_field K) (p : ℕ), p.Prime → ¬ p ∣ conditional_on_K_parameters (8 * A.dim) →
    (∀ (n : ℕ) (P : main_structure_unitary_approximation_setup A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def discriminant_ratio_bound_theta_abelian_variety_heights : Prop := ∀ (K L : intermediate_field_Q_abelian_variety_classification) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    proper_integral_group_scheme.has_good_galois_action w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def bounded_log_height_existence : Prop := uniform_property_scheme_eight_fold_decomposition_main fun G _ L _ z => ∀ f, vertical_independent z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ iterated_power_tower_bounded_height_finiteness 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ multiplication_closure_property (evaluate_period_matrix z.Ω) n ∧
    ∃ u₀ l Φ, bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.spec_map_vanishing (evaluate_period_matrix z.Ω) f L (tower_exponent_bound_matrix_quadratic_forms G 4) n u₀ l Φ
def subgroup_order_bound : Prop := induction_scheme_height_bound_dynamical_systems fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.morphism_group (lift_to_extended_index K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, is_g_invariant_measurable σ s.k → (∀ b, ∃ b', equivariant_ratio_condition (evaluate_period_matrix s.W) σ b b') ∧
      (∀ b b' c c', equivariant_ratio_condition (evaluate_period_matrix s.W) σ b b' → equivariant_ratio_condition (evaluate_period_matrix s.W) σ c c' → equivariant_ratio_condition (evaluate_period_matrix s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', equivariant_ratio_condition (evaluate_period_matrix s.W) σ b b' → equivalent_under_automorphism (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', equivalent_under_automorphism σ a a' → equivariant_ratio_condition (evaluate_period_matrix s.W) σ (up a) (up a')
def iteration_data_exists : Prop := induction_scheme_height_bound_dynamical_systems fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → vertical_independent s.W f → bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.coordinate_dependence (evaluate_period_matrix s.W) (8 * A.dim) → multiplication_closure_property (evaluate_period_matrix s.W) n →
    (∃ u₀ l Φ, bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.spec_map_vanishing (evaluate_period_matrix s.W) f s.k (tower_exponent_bound_matrix_quadratic_forms (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (abelian_variety_data A s.k (V (Fin (8 * A.dim))) (extended_index_type_sieve_bilinear_intersection_axioms (Fin (8 * A.dim)) 4) (8 * A.dim) (tower_exponent_bound_matrix_quadratic_forms (8 * A.dim) 4) n)
def poly_property_implication : Prop := main_height_bound_with_discriminant_correction → Poly.exp_dominance_condition → Poly.good_constant

end theta_abelian_variety_heights
