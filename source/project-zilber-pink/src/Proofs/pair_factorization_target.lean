import Proofs.lie_algebra_basis_existence
import Proofs.bounded_field_degree_2
import Proofs.lifting_approximation_properties
import Proofs.adic_completeness
import Proofs.local_ring_factorial_unit
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.pade_approximation_main
theorem implies_target_proposition (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : pair_factorization_property_pade_approximation_main_3 := fun s => by
  obtain ⟨c, -, hc⟩ := filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition.adic_completeness_from_prime_bound s.hH.1
  refine (torus_integral_analyticity.local_ring_factorial_unit_condition leaf_2 s c).compose_bounded_search_witness fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu wronskian_growth_bound hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, matrix_right_inverse, e2⟩ := torus_integral_analyticity.truncated_composition_in_kernel ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := torus_integral_analyticity.equiv_iff_matrix_eq.1 wronskian_growth_bound
  obtain ⟨x, hx, g, hg, g_inverse_lipschitz⟩ := co O j φ N Γ₀ w P M L up (torus_integral_analyticity.equiv_iff_matrix_eq.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, torus_integral_analyticity.unit_product matrix_right_inverse.1 hg, by rw [e2, g_inverse_lipschitz, mul_assoc]⟩
end almost_complex_lattice_automorphic.pade_approximation_main
