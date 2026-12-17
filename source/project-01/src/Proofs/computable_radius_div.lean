import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.exp_automorphism_lattice
import Proofs.algebraic_independence_grid

open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

theorem ad_equiv_t_scalar_action : ∃ R : ℕ → ℕ, Computable R ∧ ∀ g, R g ≠ 0 ∧ 8 ∣ R g ∧
    ∀ (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ℂ) (σ : RingAut ℂ), symmetric_positive_definite_imaginary Ω → c ≠ 0 →
    σ (ex (1 / R g ^ 2)) = ex (1 / R g ^ 2) →
    (∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (R g), σ (relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) / c) = relation_data_fast_growing_bounds_algebraic Ω (replace_form (project_to_tail b)) / c) → ∀ N : ℕ, N ≠ 0 →
      ∃ U, group_action_lifting.commutes_with_family (fun t : ℚ => ex t) (fun a => relation_data_fast_growing_bounds_algebraic Ω (replace_form a) / c) σ N U ∧
        ∀ l ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin g), ∃ l' ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 (Fin g), U l = l + 32 • l' :=
  computable_lattice_bound (computable_degree_bound_for_algebraic_independence.imp fun _ h g r => h.2 g r ℂ)

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
