import Proofs.bounded_field_degree_2
import Proofs.valuation_embedding_lifting_3

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 fast_growing_bounds_algebraic.Y
theorem bounded_prime_height_bound [sc_extended_class] {S : bound_predicate} {j k : ℕ} {X : Prop} {P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop} {e : X = uniformly_eventually_holds_p_adic_valuation_galois_2 P}
    (o : X) (h : algebraic_group_decomposition.bounded_prime_existence (algebraic_group_decomposition.product_dimension_structure · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C), Top.is_zero_or_monomial D →
    root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds D).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds C).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod S))) k theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p), e.tolocal_data_structure_weight_decomposition_proximity = g → c < p → P e c :=
  fun D C g s => filter_add_step 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k b a), h.2⟩
end fast_growing_bounds_algebraic.bounded_field_degree_framework
