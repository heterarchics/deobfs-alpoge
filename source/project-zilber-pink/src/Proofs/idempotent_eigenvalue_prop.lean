import Proofs.p_adic_relation_props
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p M M' d d' : ℕ} {y y' y'' z z' : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ} {γ γ' : gl_int D.n}
  {a a' a'' b k k' η : sq_matrix D.n (contraction_like_map p)}
def main_prop_definition_idempotent_eigenvalue_bounds : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 8)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => ∀ d α, multiplier_structure D D d α → semiconj_map p α ∈ unit_approximation_set D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.is_pull_family x y E →
  ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound α = g * E
section
variable {v : matrix_degree_bounded.transcendental_witness p}
variable [Fact p.Prime] {s : matrix_degree_bounded.CoefficientData} {c : refined_local_solution_data v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : p_adic_data_structure D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
