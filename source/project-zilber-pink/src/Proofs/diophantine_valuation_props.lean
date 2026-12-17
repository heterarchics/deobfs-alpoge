import Proofs.p_adic_valuation_approximation
import Proofs.bounded_field_degree_2
import Proofs.integral_adjoin_bounds
import Proofs.bounded_coefficient_decomposition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.diophantine_valuation_approximation
open Matrix Complex data_bundle_almost_complex_lattice_automorphic NumberField
open frobenius_lift_framework (rule_entry commutant_of_lie_element dvd_map graded_structure)
open uniform_diophantine_structural_data (good_function_structure_probabilistic_independence_bounds germ_data_structure theta_function_properties_trace_identities_and_valuation_bounds structure_morphism)
def diophantine_approximation_property_diophantine_valuation_approximation (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.bounded_field_degree_framework.good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds r₀))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 37) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.bounded_field_degree_framework.good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds r₀))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 37) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (c' : ℕ) => fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.bounded_field_degree_framework.good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds r₀))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 37) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (ζ : ℂ) => 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : rule_entry p) y γ, has_relatively_compact_range v → theta_function_properties_trace_identities_and_valuation_bounds D r₀ y → congruent_mod_n r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → good_function_structure_probabilistic_independence_bounds (S.C D) v y →
    (S.C D).is_Galois_equivariant_pair v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, germ_data_structure (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ dvd_map c p ∧ fast_growing_bounds_algebraic.bounded_field_degree_framework.def_adjoin_integral_condition p (p ^ c') δ
variable {n l : ℕ} (H : graded_structure n l) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def valuation_factorization_property : Prop := algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer O ϖ → algebraic_group_decomposition.base_change_data c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → parameter_conditions H Λ O.toSubring ϖ μ b →
    parameter_conditions H Λ O.toSubring ϖ μ (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * b * H.nat_poly_bound_growth_bound_predicates ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ algebraic_group_decomposition.G H Λ O.toSubring, ∀ u, w * H.nat_poly_bound_growth_bound_predicates μ u = H.nat_poly_bound_growth_bound_predicates μ' u * w) ∧ def_null_condition H Λ O.toSubring ϖ ν k₀ ∧
      def_null_condition H Λ O.toSubring ϖ (ν + μ') k ∧ def_null_condition H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.nat_poly_bound_growth_bound_predicates μ' ϖ * k'
def polynomial_matrix_property : Prop := algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  algebraic_group_decomposition.base_change_data c O.toSubring → ∀ ν k, def_null_condition H Λ O.toSubring ϖ ν k → ∃ B : sq_matrix _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ algebraic_group_decomposition.T H O.toSubring ∧
    def_null_condition H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B
end almost_complex_lattice_automorphic.diophantine_valuation_approximation
