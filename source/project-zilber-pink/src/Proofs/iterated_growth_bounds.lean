import Proofs.denominator_integrality_equiv
import Proofs.metric_decomp_properties
import Proofs.self_referential_existence

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
variable {F : ℕ → ℕ} (g : fast_growing_structure F)
theorem degree_one_property_transfer {h i n R : ℕ} {P : ℕ → Prop} (x : @root_system_parameters (scaled_matrix g) _ ((theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod .top) (tower_10_pow_100 h) theta_function_properties_trace_identities_and_valuation_bounds P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ iterate_99^[i] F R, P c := (@root_system_parameters.bound_witness (scaled_matrix g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (lower_bound_iterate g e R), a.2⟩
theorem chart_existence_from_domain_regular (h : @almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.decomposition_property_matrix_determinant_diophantine_approximation (scaled_matrix g)) : X.self_referential_bounded_existence_a (iterate_99^[784] F) := fun n _ _ l => degree_one_property_transfer g (h n) l (by decide)
theorem rational_num_bound (h : @almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.metric_dominations_property (scaled_matrix g)) : X.ackermann_growth_bounds_3 (iterate_99^[784] F) := fun n _ _ l => degree_one_property_transfer g (h n) l (by decide)
theorem computable_list_tail (h : @almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.sum_bound_property (scaled_matrix g)) : X.sum_decay_bound (iterate_99^[784] F) := fun n _ _ l => degree_one_property_transfer g (h n) l (by decide)
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
