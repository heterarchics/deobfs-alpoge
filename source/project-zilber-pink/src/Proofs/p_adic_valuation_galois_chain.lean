import Proofs.local_field_compatibility
import Proofs.bounded_field_degree_2
import Proofs.hensel_teichmuller_lift_steps
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix IsLocalRing
open frobenius_lift_framework (graded_structure)
variable {p : ℕ} (e : Loc p)
def field_ring_extension_property : Prop := algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), algebraic_group_decomposition.base_change_data c (⊤ : Subring K) →
  ∀ g : sq_matrix _ K, g.map ι ∈ algebraic_group_decomposition.G H Λ ⊤ → g ∈ algebraic_group_decomposition.G H Λ ⊤
def p_adic_approximation_property_p_adic_valuation_galois_2_2 : Prop := ∀ s : approx_condition_A, fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds s) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun ε => fast_growing_bounds_algebraic.Y.root_system_parameters (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds s) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < ε ∧ ∀ p (e : Loc p), e.toapprox_condition_A = s → c < p → ∀ (F : Subfield ℂ) (T : bounded_degree_condition_witness_weighted_valuation p ε e.K F), e.compatibility_condition_extension_data_boundedness T →
  ∀ Λ ϱ (B : ℕ), e.toroidal_decomposition_data Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ algebraic_group_decomposition.T e.H ⊤, ∃ bound_3 ∈ algebraic_group_decomposition.G e.H Λ (⊤ : Subring F),
    bound_3.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * bound_3 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), bound_3⁻¹ * bound_3.map g ∈ algebraic_group_decomposition.N e.H Λ T.O.toSubring
def valuation_subring_decomposition : Prop := algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer O v → algebraic_group_decomposition.base_change_data c O.toSubring → ∀ k ∈ algebraic_group_decomposition.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : vec_2 _ F, main_arithmetic_geometry_results H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ strict_weight_vanishing H μ (k * ex H Z)
def frobenius_conjugation_property : Prop := algebraic_group_decomposition.bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : bounded_degree_condition_witness_weighted_valuation p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → diophantine_valuation_approximation.parameter_conditions H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ algebraic_group_decomposition.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ algebraic_group_decomposition.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ algebraic_group_decomposition.N H Λ T.O.toSubring) →
  ∃ h ∈ algebraic_group_decomposition.G H Λ (⊤ : Subring K), (∃ k ∈ algebraic_group_decomposition.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.nat_poly_bound_growth_bound_predicates μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ algebraic_group_decomposition.G H Λ (⊤ : Subring K), poly_q T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ algebraic_group_decomposition.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ algebraic_group_decomposition.G H Λ T.W.toSubring ∧
    ∃ w ∈ algebraic_group_decomposition.N H Λ (⊤ : Subring F), ∃ k ∈ algebraic_group_decomposition.G H Λ T.O.toSubring, poly_q T.O T.v k ∧ strict_weight_vanishing H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def frobenius_conjugation_implication_chain : Prop := algebraic_group_decomposition.frobenius_twist_property → algebraic_group_decomposition.primitive_root_twist_property → frobenius_conjugation_property
def full_implication_chain_p_adic_valuation_galois_2 : Prop := existence_of_ramified_extension → field_ring_extension_property → p_adic_approximation_property_p_adic_valuation_galois_2_2 → valuation_subring_decomposition → frobenius_conjugation_property → main_p_adic_condition
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
