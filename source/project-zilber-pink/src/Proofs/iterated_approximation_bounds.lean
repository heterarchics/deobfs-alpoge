import Proofs.reindex_structure_transfer
import Proofs.constructible_curve_infimum

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial
open approximation_growth_bounds (definable_set_via_polynomials)

def main_growth_condition : Prop := ∀ F, sufficient_hypotheses_structure F → ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) R, bounded_integral_element_bounded_integrality D R → is_constructible_curve C → degree_bound_function_property D (C.θ 3) fun d => iterate_99 F (d + R)
def hypotheses_chain : Prop := matrix_transform_vanishing → transfer_structural_properties → auxiliary_system_transfer → degree_growth_transfer → fast_growing_bounds_algebraic.F.spec_condition_for_adjoined → fast_growing_bounds_algebraic.F.reduction_exists → main_growth_condition
def inductive_bound_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) ζ a, growth_param_conditions b → seminorm_structure C 3 b → a ≤ b → Monotone c →
  presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ' 3 b ζ → fast_growing_bounds_algebraic.F.structure_equiv_lift D (C.θ 3) θ' ζ a → (∀ δ V, definable_set_via_polynomials D.X (C.θ 3) Set.univ δ V → bounded_multiplicity_condition_fast_growing_bounds_algebraic D (C.θ 3) Set.univ (c δ) V) →
  bounded_finiteness_of_irreducible_components D.L D.y₀ (tag_of D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def iterated_bound_prop : Prop := ∀ n (L : structure_alt_jac n), ∀ J ∈ special_mu_set L, ∀ Λ Γ i (c : ℕ → ℕ), growth_param_conditions i → witt_eval2_map_commute L J Λ i → witt_eval2_map_commute L J Γ i → Monotone c →
  bounded_finiteness_of_irreducible_components L J Λ c → bounded_finiteness_of_irreducible_components L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def iterated_bound_conclusion : Prop := main_growth_condition → iterate_covering_property → inductive_bound_prop → iterated_bound_prop → period_axiom → ∀ F, sufficient_hypotheses_structure F → auxiliary_field_reduction F → uniform_bounded_finiteness

end fast_growing_bounds_algebraic.U
