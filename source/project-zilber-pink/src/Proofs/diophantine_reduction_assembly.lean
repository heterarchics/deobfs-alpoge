import Proofs.uniform_span_approximation
import Proofs.growth_bound_predicates_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open W (irreducibility_and_nonzero theta_functoriality)
open MvPolynomial (eval) in
def diophantine_approximation_property_main_reduction_assembly_3 : Prop := ∀ g, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.chain_threshold_structure (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 56) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds g) fun M => ∀ (D : data_bundle_almost_complex_lattice_automorphic) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → irreducibility_and_nonzero D → transfer_structure_embedding_tower_proportionality (g := g) D 1 r τ B q →
  section_retraction_structure D 1 τ p b 𝒥 → theta_transformation_determinant_condition g M b → filtration_pair D Γ Y → good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d → let z := fun y => matrix_quadratic_form_bounds.rational_theta_series (M * (3 * d)) (τ y)
  analytic_local_parametrization D.X z (W.derivation_as_end D) ∧ ∀ k f, poly_degree_bound_structure D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem diophantine_approximation_property_main_reduction_assembly_3.exists_witness_bounded_search_witness : diophantine_approximation_property_main_reduction_assembly_3  → diophantine_approximation_property_main_reduction_assembly_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance diophantine_approximation_property_main_reduction_assembly_3.coe : Coe (diophantine_approximation_property_main_reduction_assembly_3 ) (diophantine_approximation_property_main_reduction_assembly_2 ) := ⟨diophantine_approximation_property_main_reduction_assembly_3.exists_witness_bounded_search_witness⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
