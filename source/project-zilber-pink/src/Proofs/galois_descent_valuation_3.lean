import Proofs.galois_descent_valuation_6
import Proofs.bounded_field_degree_2
import Proofs.frobenius_lift_compatibility
import Proofs.root_extraction_torsion
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Polynomial data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry map_int_to_rat Eqv OpSubgroupStructure dvd_map)
open uniform_diophantine_structural_data (good_function_structure_probabilistic_independence_bounds theta_function_properties_trace_identities_and_valuation_bounds)
open diophantine_valuation_approximation (has_relatively_compact_range)
open Top (filtration_structure_filtration_weight_decomposition)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)
variable (D : data_bundle_almost_complex_lattice_automorphic)
variable {D}
section
variable {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : filtration_structure_module_map_teichmuller_2.p_adic_data_structure D C p)
end
def extension_property_galois_descent_and_valuation_bounds : Prop := filtration_structure_module_map_teichmuller_2.tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def deep_approximation_existence (S : zeta_measure_structure) : Prop := ∀ D, Top.is_zero_or_monomial D → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.bounded_field_degree_framework.good_point_structure_analytic_rigidity_jet_transfer S D).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds D)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun (k : filtration_structure_filtration_weight_decomposition) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, is_maximal_toroidal_subalgebra D 𝔱 x → good_element_structure_valuation_integral_closure_convergence D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : rule_entry q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) → (S.C D).is_Galois_equivariant_pair w.σ x x u → ∃ ψ, is_toroidal_homomorphism D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (map_int_to_rat (u M))) ∧ ∀ (z : vec_2 D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = (k : ℂ) • z → matrix_degree_bounded.le_pow_base_bound ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def main_theorem_level_6 : Prop := ring_homomorphism_properties → uniqueness_via_bilinear_form → unit_eigenvalue_condition → base_data_existence_prop → good_point_implies_valuation → ∀ S, filtration_structure_module_map_teichmuller_2.algebraic_fixed_point_property S → deep_approximation_existence S
def strong_implies_main : Prop := transfer_structure_congruence.galois_analytic_division_framework → transfer_structure_congruence.diophantine_approximation_and_covering → ring_homomorphism_properties → uniqueness_via_bilinear_form → unit_eigenvalue_condition → exists_torsion_bound → base_data_existence_prop → main_approximation_theorem_galois_descent_and_valuation_bounds → ∀ S, deep_approximation_existence S → filtration_structure_module_map_teichmuller_2.integral_frobenius_property S
def conditional_main_theorem_galois_descent_and_valuation_bounds : Prop := unit_eigenvalue_condition → root_extraction_property_galois_descent_and_valuation_bounds → torsion_order_bound_galois_descent_and_valuation_bounds → filtration_structure_module_map_teichmuller_2.root_extraction_property_p_adic_valuation_galois_2_2
variable (C : D.galois_descent_data_approximation_admissibility) (l : ℕ) [Fact l.Prime]
end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
